import KcoreSpec.FreeSequenceCheck
import KcoreSpec.NoModel

set_option autoImplicit false

namespace KCore.FreeSequenceConflict
open ML KoreAML Faithful TieCheck

section
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

private theorem genAt (hD : DefOK I) {s : String} {g : KoreAML.Gen} {xs : List M}
    (hs : ∀ p ∈ ConsEntail.funPremises s g, I ⊧ᴵ p)
    (hx : All2 (InS I) g.argSorts xs) :
    ∃ y, InS I s y ∧ ∀ m, GS I s g xs m ↔ m = y :=
  fun_at hD (ConsEntail.funItem_entailed hD hs) hx.length.symm (fun _ _ _ ha hb => hx.get hb ha)

private theorem genInterp {s : String} {g : KoreAML.Gen} {xs : List M} {ps : List P}
    {e : Valuation M} {y : M} (hy : ∀ m, GS I s g xs m ↔ m = y)
    (hp : All2 (fun (p : P) x => ∀ m, p.interpret I e m ↔ m = x) ps xs) :
    ∀ m, (Cons.genPat s g ps).interpret I e m ↔ m = y := by
  intro m
  rw [genPat_eq, interp_appList_sing _ _ _ hp]
  simpa only [GS, (genHead_closed s g).interp e val0] using hy m

private def values (β q x : M) : Valuation M := listVal [β, q, x, x]

/-- Instantiate either equation at the same K argument q and the same Boolean element b.
The variable of the positive row and the two variables of the negative row may have different values. -/
private theorem rowAt {r : Overlap} {positive : Bool} (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat)
    (he : I ⊧ᴵ law r positive) {κ β : M}
    (hK : ∀ (e : Valuation M) a, (sortP "K").interpret I e a ↔ a = κ) (hκ : IsSort I κ)
    (hB : ∀ (e : Valuation M) a, (sortP "Bool").interpret I e a ↔ a = β) (hβ : IsSort I β)
    {q x b : M} (hq : InS I "K" q) (hx : InS I r.sort x) (hb : InS I "Bool" b)
    (hin : (input r positive).interpret I (values β q x) q) :
    (∃ a, I.evalSymb (.symbol r.predicate) a ∧ I.evalApp a q b) ↔ (boolDV positive).interpret I val0 b := by
  let e := values β q x
  have hR : ∀ a, (X 1).interpret I e a ↔ a = β := fun _ => Iff.rfl
  have hb' := (ConsEntail.inS_iff_inh hB b).mp hb
  have inh := (interp_inhOf_of hR).mpr hb'
  have gR : (sortGuard ⟨1⟩).interpret I e b := (interp_member hD).mpr (interp_sortsDomain.mpr hβ)
  have gv {i : Nat} {s : String} (h : InS I s (e.evalEvar ⟨i⟩)) :
      ((⟨i⟩ : EVar) ∈∈ inhOf (sortP s) : P).interpret I e b :=
    (interp_member hD).mpr ((inS_iff e).mpr h)
  have guards := he e b
  unfold law guarded at guards
  have qrow := guards (by
    cases positive
    · exact interp_sAnd.mpr ⟨gR, interp_sAnd.mpr ⟨gv (i := 2) hq,
        interp_sAnd.mpr ⟨gv (i := 3) hx, gv (i := 4) hx⟩⟩⟩
    · exact interp_sAnd.mpr ⟨gR, interp_sAnd.mpr ⟨gv (i := 2) hq, gv (i := 3) hx⟩⟩)
  have top := (interp_sTop hD (s := X 1) (by decide) _).mpr inh
  have hq' := (ConsEntail.inS_iff_inh hK q).mp hq
  have hm := (interp_sIn (φ := X 2) (ψ := input r positive) hD hc (hK e) hR hκ hβ
    (fun _ ha => (interp_evar.mp ha) ▸ hq') b).mpr ⟨⟨q, rfl, hin⟩, hb'⟩
  have eq := (interp_sImp.mp (((interp_equal hD).mp qrow b).mpr inh)).2
    (interp_sAnd.mpr ⟨top, interp_sAnd.mpr ⟨hm, top⟩⟩)
  have atB := ((interp_sEquals hD hc (hB e) hR hβ hβ b).mp eq).2 b hb'
  rw [interp_sAnd, and_iff_left ((interp_sTop (s := sortP "Bool") hD (by rfl) _).mpr ((inS_iff e).mpr hb))] at atB
  have lhs : (sym (.symbol r.predicate) ⬝ X 2).interpret I e b ↔
      ∃ a, I.evalSymb (.symbol r.predicate) a ∧ I.evalApp a q b := by
    rw [interpret_app]
    constructor
    · rintro ⟨a, _, hf, rfl, ha⟩; exact ⟨a, hf, ha⟩
    · rintro ⟨a, hf, ha⟩; exact ⟨a, q, hf, rfl, ha⟩
  exact lhs.symm.trans (atB.trans (((Closed.sym _).app (Closed.sym _) : Closed (boolDV positive)).interp e val0 b))

private abbrev sem : Semantics :=
  { lib := {}, sortNames := [], symNames := [], userSorts := [], ctors := [], fns := []
    userSubsorts := [], pgmSort := Srt.k, rules := [] }

private theorem clash {r : Overlap} {Rs Cs Hs k} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (boolSort : srt "Bool" ∈ Spec.hookedSorts k "BOOL.Bool")
    (sat : ∀ p ∈ premises r, I ⊧ᴵ p) (yes : I ⊧ᴵ law r true) (no : I ⊧ᴵ law r false) : False := by
  have hD := defOK_of (sat_definedness hI)
  have pairP : ∀ p ∈ ConsEntail.funPremises r.sort (pairGen r), I ⊧ᴵ p :=
    fun p hp => sat p (by simp only [premises, List.mem_append]; exact .inl (.inl (.inl (.inr hp))))
  have injP : ∀ p ∈ ConsEntail.funPremises "KItem" (.inj r.sort), I ⊧ᴵ p :=
    fun p hp => sat p (by simp only [premises, List.mem_append]; exact .inl (.inl (.inr hp)))
  have nilP : ∀ p ∈ ConsEntail.funPremises "K" nilGen, I ⊧ᴵ p :=
    fun p hp => sat p (by simp only [premises, List.mem_append]; exact .inl (.inr hp))
  have seqP : ∀ p ∈ ConsEntail.funPremises "K" seqGen, I ⊧ᴵ p :=
    fun p hp => sat p (by simp only [premises, List.mem_append]; exact .inr hp)
  obtain ⟨x, hx⟩ := nonempty_of hD (n := "Sort" ++ r.sort) (b := false)
    (sat _ (by simp only [premises, List.mem_append]; exact .inl (.inl (.inl (.inl (.head _)))))) (e := val0)
  obtain ⟨p, hp, pair⟩ := genAt hD pairP (xs := [x,x]) (.cons hx (.cons hx .nil))
  obtain ⟨i, hi, inj⟩ := genAt hD injP (xs := [p]) (.cons hp .nil)
  obtain ⟨n, hn, nilV⟩ := genAt hD nilP (xs := []) .nil
  obtain ⟨q, hq, seqV⟩ := genAt hD seqP (xs := [i,n]) (.cons hi (.cons hn .nil))
  obtain ⟨β, hB, hβ⟩ := ConsEntail.sortOf hD (s := "Bool") (sat _ (by simp only [premises, List.mem_append]; exact .inl (.inl (.inl (.inl (.tail _ (.head _)))))))
  obtain ⟨κ, hK, hκ⟩ := ConsEntail.sortOf hD (s := "K") (nilP _ (by simp [ConsEntail.funPremises]))
  have hc := nilP ceilDefItem.pat (by simp [ConsEntail.funPremises])
  have bv := value_of_domainLiteral (c := sem) (s := Srt.bool) (l := .bool true)
    (.inr (.inr ⟨boolSort, .inl rfl⟩)) hI
  change I ⊧ᴵ sExists ⟨1⟩ (sortP "Bool") (boolDV true ≡ .evar ⟨1⟩) at bv
  obtain ⟨b, hmem, hval⟩ := interp_sExists.mp (bv val0 default)
  have hmem' := (interp_member hD).mp hmem
  simp only [Function.update_same] at hmem'
  have hb : InS I "Bool" b := (inS_iff _).mp hmem'
  have htrue : (boolDV true).interpret I val0 b := by
    have h := ((interp_equal hD).mp hval b).mpr (by simp)
    exact (((Closed.sym _).app (Closed.sym _) : Closed (boolDV true)).interp _ val0 b).mp h
  have positive : (input r true).interpret I (values β q p) q :=
    (genInterp seqV (.cons (genInterp inj (.cons (fun _ => Iff.rfl) .nil))
      (.cons (genInterp nilV .nil) .nil)) q).mpr rfl
  have negative : (input r false).interpret I (values β q x) q :=
    (genInterp seqV (.cons (genInterp inj (.cons
      (genInterp pair (.cons (fun _ => Iff.rfl) (.cons (fun _ => Iff.rfl) .nil))) .nil))
      (.cons (genInterp nilV .nil) .nil)) q).mpr rfl
  have hpred := (rowAt hD hc yes hK hκ hB hβ hq hp hb positive).mpr htrue
  have hfalse := (rowAt hD hc no hK hκ hB hβ hq hx hb negative).mp hpred
  have apart := distinct_of_domainLiterals (c := sem) (s := Srt.bool) (l := .bool true) (r := .bool false)
    (.inr (.inr ⟨boolSort, .inl ⟨rfl,rfl⟩⟩)) hI
  exact (interpret_neg.mp (apart val0 b)) (interpret_conj.mpr ⟨htrue, hfalse⟩)

omit [Inhabited M] in
private theorem checkedLaw {Rs Cs Hs k r b} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (h : (Spec.eqSpec k).any (matchesLaw k r b) = true) : I ⊧ᴵ law r b := by
  obtain ⟨row, hr, hm⟩ := List.any_eq_true.mp h
  simp only [matchesLaw, Bool.and_eq_true, decide_eq_true_eq] at hm
  have he := hm.2
  rw [← he]
  apply hI _ (.inl (specFull_of_mem (List.mem_append_right _ ?_)))
  simp only [Spec.convSentences, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inl (.inr ⟨row, hr, rfl⟩)))))

/-- The sequence predicate conflict has no model under kk:t397-functional-attribute-alone#functional-axiom.
The two equations apply to the same inhabited sequence in every theory choosing that reading. -/
theorem check_noModel {Rs Cs Hs k} (hR : Spec.ReadingId.functionalAttr ∈ Rs) (h : check k = true) :
    ¬ (I ⊧ᴵP theory Rs Cs Hs k) := by
  intro hI
  simp only [check, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨_, _, r, _, ⟨⟨⟨hn, hy⟩, ⟨_, hb, rfl⟩⟩, hs⟩⟩ := h
  apply clash hI hb _ (checkedLaw hI (List.any_eq_true.mpr hy)) (checkedLaw hI (List.any_eq_true.mpr hn))
  intro p hp
  obtain ⟨it, hi, he⟩ := hs p hp
  rw [← he]
  split at hi
  · have live : Spec.ReadingId.functionalAttr ∈ Spec.liveReadings Rs := List.mem_filter.mpr ⟨hR, by decide⟩
    exact hI _ (.inr (readingsFull_of_reading live hi))
  · exact hI _ (.inl (specFull_of_mem (List.mem_append_left _ hi)))

end
end KCore.FreeSequenceConflict

/-- Any reported contradiction rules out a model of the theory under its chosen readings. -/
theorem KCore.NoModelCheck.conflictScope_noModel {M : Type} [Inhabited M] {I : ML.Interpretation KoreAML.Sym M}
    {Rs Cs Hs k scope} (h : conflictScope? Rs Cs k = some scope) : ¬ (I ⊧ᴵP TieCheck.theory Rs Cs Hs k) := by
  unfold conflictScope? at h
  split at h
  next hc => exact fun hI => contradiction_noModel hc (fun p hp => hI p (.inl hp))
  next =>
    split at h
    next hc =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      exact FreeSequenceConflict.check_noModel hc.1 hc.2
    next => contradiction
