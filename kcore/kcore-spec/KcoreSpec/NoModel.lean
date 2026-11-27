import KcoreSpec.NoModelCheck
import KcoreSpec.FunctionBound
import KcoreSpec.SchemaObligations

set_option autoImplicit false

namespace KCore.HookEquationConflict
open ML KoreAML Faithful TieCheck

private abbrev fixedSem : Semantics :=
  { lib := {}, sortNames := [], symNames := [], userSorts := [], ctors := [], fns := []
    userSubsorts := [], pgmSort := Srt.k, rules := [] }

section
variable {k : Kore.Definition} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

omit [Inhabited M] in
private theorem sat_empty (hI : I ⊧ᴵP Spec.specFull k) : I ⊧ᴵP theory [] [] [] k := by
  intro p hp
  rcases hp with h | h
  · exact hI p h
  · change Spec.readingsFull k [] [] [] p at h
    simp [Spec.readingsFull, Spec.readingsP, Spec.liveReadings] at h

omit [Inhabited M] in
private theorem ceilLaw (hI : I ⊧ᴵP Spec.specFull k) : I ⊧ᴵ ceilDefItem.pat := by
  apply hI _ (specFull_of_mem (List.mem_append_left _ (List.mem_append_left _ ?_)))
  simp only [Theory.ofDefinition, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact .inl (.inl (.inr (.inr trivial)))

private theorem carrier (hI : I ⊧ᴵP Spec.specFull k) {N : String} (hs : literalSortDeclared k N = true) :
    ∃ σ, (∀ a, I.evalSymb (.sort ("Sort" ++ N)) a ↔ a = σ) ∧ IsSort I σ := by
  simp only [literalSortDeclared, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hs
  obtain ⟨⟨_, _, b⟩, hd, rfl, rfl⟩ := hs
  apply sortConst_of (b := b) (defOK_of (sat_definedness (sat_empty hI)))
  apply hI _ (specFull_of_mem (List.mem_append_left _ (List.mem_append_left _ ?_)))
  change (sortConstantItem _) ∈ (Theory.ofDefinition k).signature
  simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, hd, rfl⟩))))))

private theorem literalPoint {N l : String} {σ : M}
    (hI : I ⊧ᴵP Spec.specFull k) (hS : ∀ a, I.evalSymb (.sort ("Sort" ++ N)) a ↔ a = σ)
    (law : I ⊧ᴵ sExists ⟨1⟩ (sortP N) (ClosedEntail.dvPat l N ≡ .evar ⟨1⟩)) :
    ∃ x, Inh I σ x ∧ ∀ (e : Valuation M) a, (ClosedEntail.dvPat l N).interpret I e a ↔ a = x := by
  have hD := defOK_of (sat_definedness (sat_empty hI))
  obtain ⟨x, hx, he⟩ := interp_sExists.mp (law val0 default)
  have hmem := (interp_member hD).mp hx
  simp only [Function.update_same] at hmem
  refine ⟨x, (interp_inhOf_of hS).mp hmem, fun e a => ?_⟩
  have ha := (interp_equal hD).mp he a
  simp only [interp_evar, Function.update_same] at ha
  exact ((show Closed (ClosedEntail.dvPat l N) from (Closed.sym _).app (Closed.sym _)).interp e _ a).trans ha

private theorem intPoint (hI : I ⊧ᴵP Spec.specFull k) (ht : srt "Int" ∈ Spec.intSorts k)
    (n : Int) {σ : M} (hS : ∀ a, I.evalSymb (.sort "SortInt") a ↔ a = σ) :
    ∃ x, Inh I σ x ∧ ∀ (e : Valuation M) a, (lit n).interpret I e a ↔ a = x := by
  apply literalPoint (N := "Int") hI hS
  exact value_of_domainLiteral (c := fixedSem) (s := Srt.int) (l := .int n)
    (.inl ⟨ht, by simp [Lit.text]⟩) (sat_empty hI)

private theorem clash {f : String} (hI : I ⊧ᴵP Spec.specFull k)
    (hs : literalSortDeclared k "Int" = true) (ht : srt "Int" ∈ Spec.intSorts k)
    (he : I ⊧ᴵ projection f) (hg : I ⊧ᴵ graph f) : False := by
  have hD := defOK_of (sat_definedness (sat_empty hI))
  have hc := ceilLaw hI
  obtain ⟨σ, hS, hσ⟩ := carrier hI hs
  obtain ⟨zero, hz, h0⟩ := intPoint hI ht 0 hS
  obtain ⟨one, ho, h1⟩ := intPoint hI ht 1 hS
  let e : Valuation M := ⟨fun i => if i = ⟨1⟩ then σ else if i = ⟨4⟩ then one else zero, val0.evalSvar⟩
  have hR : ∀ a, R.interpret I e a ↔ a = σ := fun _ => Iff.rfl
  have sguard : (sortGuard ⟨1⟩).interpret I e zero :=
    (interp_member hD).mpr (interp_sortsDomain.mpr hσ)
  have gvar {i : EVar} (h : Inh I σ (e.evalEvar i)) : (i ∈∈ inhOf S : P).interpret I e zero :=
    (interp_member hD).mpr ((interp_inhOf_of hS).mpr h)
  have topR : (sTop R).interpret I e zero :=
    (interp_sTop hD (by decide) _).mpr ((interp_inhOf_of hR).mpr hz)
  have mem {i : EVar} {p : P} (hi : Inh I σ (e.evalEvar i)) (hp : p.interpret I e (e.evalEvar i)) :
      (sIn S R (.evar i) p).interpret I e zero :=
    (interp_sIn (S := S) hD hc hS hR hσ hσ (fun _ ha => (interp_evar.mp ha) ▸ hi) _).mpr ⟨⟨_, rfl, hp⟩, hz⟩
  have row := he e zero (interp_sAnd.mpr ⟨sguard, interp_sAnd.mpr ⟨gvar hz,
    interp_sAnd.mpr ⟨gvar hz, gvar ho⟩⟩⟩)
  have imp := ((interp_equal hD).mp row zero).mpr ((interp_inhOf_of hR).mpr hz)
  have eq := (interp_sImp.mp imp).2 (interp_sAnd.mpr ⟨topR,
    interp_sAnd.mpr ⟨mem (i := ⟨2⟩) hz (p := X) rfl,
      interp_sAnd.mpr ⟨mem (i := ⟨4⟩) ho ((h1 e one).mpr rfl), topR⟩⟩⟩)
  have proj := ((interp_sEquals (S := S) hD hc hS hR hσ hσ zero).mp eq).2
  have atZero := (proj zero hz).mpr (interp_sAnd.mpr ⟨rfl,
    (interp_sTop hD (by decide) _).mpr ((interp_inhOf_of hS).mpr hz)⟩)
  have graphEq := (interp_equal hD).mp (hg e zero sguard) zero
  have graphAt := ((interp_sEquals (S := S) hD hc hS hR hσ hσ zero).mp
    (graphEq.mpr ((interp_inhOf_of hR).mpr hz))).2 zero hz
  have zlit : (lit 1).interpret I e zero := graphAt.mp
    ((interp_app_congr (interp_app_congr (φ := headP f) (ψ := X0) (ψ' := lit 0) (e := e) (e' := e) (fun _ => Iff.rfl)
      (fun a => (h0 e a).symm)) (ψ := X1) (ψ' := lit 1) (fun a => (h1 e a).symm) zero).mp atZero)
  have apart := distinct_of_statedLiterals (c := fixedSem) (s := Srt.int) (l := .int 0) (r := .int 1)
    hs (sat_empty hI) (hI _ (.inr (.inl (.inr (.inl ⟨_, ht, _, _, 0, 1, by decide, by decide,
      .inr (.inl ⟨by decide, rfl⟩)⟩)))))
  exact (interpret_neg.mp (apart e zero)) (interpret_conj.mpr ⟨(h0 e zero).mpr rfl, zlit⟩)

theorem check_noModel (h : check k = true) (hI : I ⊧ᴵP Spec.specFull k) : False := by
  simp only [check, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨i, ax⟩, hi, f, _, ⟨⟨⟨hp, ⟨d, hd, ⟨_, hr⟩, a, ha, hg⟩⟩, hs⟩, ht⟩⟩ := h
  obtain ⟨_, ht, rfl⟩ := ht
  apply clash hI hs ht
  · rw [← hp]
    apply hI _ (specFull_of_mem (List.mem_append_right _ ?_))
    simp only [Spec.convSentences, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, hi, rfl⟩)))))
  · rw [← hg]
    exact hI _ (.inr (.inl (.inl ⟨d, hd, hr, .inl ⟨rfl, _, _, ha, rfl⟩⟩)))

end
end KCore.HookEquationConflict


namespace KCore.TotalEnsuresConflict
open ML KoreAML Faithful TieCheck HookEquationConflict

section
variable {k : Kore.Definition} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

private theorem clash {f cmp : String} (hI : I ⊧ᴵP Spec.specFull k)
    (hi : literalSortDeclared k "Int" = true) (hb : literalSortDeclared k "Bool" = true)
    (ht : srt "Int" ∈ Spec.intSorts k) (hB : srt "Bool" ∈ Spec.hookedSorts k "BOOL.Bool")
    (he : I ⊧ᴵ ensuresLaw f cmp) (hf : I ⊧ᴵ functionalLaw f) (hg : I ⊧ᴵ falseGraph cmp) : False := by
  have hD := defOK_of (sat_definedness (sat_empty hI))
  have hc := ceilLaw hI
  obtain ⟨σ, hS, hσ⟩ := carrier hI hi
  obtain ⟨β, hBool, hβ⟩ := carrier hI hb
  obtain ⟨x, hx, negOne⟩ := intPoint hI ht (-1) hS
  obtain ⟨b, hbS, hfalse⟩ := literalPoint (N := "Bool") (l := "false") hI hBool
    (value_of_domainLiteral (c := fixedSem) (s := Srt.bool) (l := .bool false)
      (.inr (.inr ⟨hB, .inr rfl⟩)) (sat_empty hI))
  let e : Valuation M := ⟨fun i => if i = ⟨1⟩ then σ else x, val0.evalSvar⟩
  have hR : ∀ a, R.interpret I e a ↔ a = σ := fun _ => Iff.rfl
  have gR : (sortGuard ⟨1⟩).interpret I e x := (interp_member hD).mpr (interp_sortsDomain.mpr hσ)
  have gx {i : EVar} (h : e.evalEvar i = x) : (i ∈∈ inhOf S : P).interpret I e x :=
    (interp_member hD).mpr ((interp_inhOf_of hS).mpr (h ▸ hx))
  have inh : (inhOf R).interpret I e x := (interp_inhOf_of hR).mpr hx
  have topR := (interp_sTop hD (s := R) (by decide) _).mpr inh
  have pre := (interp_sIn (S := S) (φ := X0) (ψ := X) hD hc hS hR hσ hσ
    (fun _ ha => (interp_evar.mp ha) ▸ hx) x).mpr ⟨⟨x, rfl, rfl⟩, hx⟩
  have row := he e x (interp_sAnd.mpr ⟨gR, interp_sAnd.mpr ⟨gx (i := ⟨2⟩) rfl, gx (i := ⟨3⟩) rfl⟩⟩)
  have eq := (interp_sImp.mp (((interp_equal hD).mp row x).mpr inh)).2
    (interp_sAnd.mpr ⟨topR, interp_sAnd.mpr ⟨pre, topR⟩⟩)
  have funRow := hf e x (interp_sAnd.mpr ⟨gR, gx (i := ⟨3⟩) rfl⟩)
  obtain ⟨y, gy, hy⟩ := interp_sExists.mp (((interp_equal hD).mp funRow x).mpr inh)
  let ey : Valuation M := ⟨Function.update e.evalEvar ⟨2⟩ y, e.evalSvar⟩
  have hyR : ∀ a, R.interpret I ey a ↔ a = σ := fun _ => Iff.rfl
  have yIn : Inh I σ y := (interp_inhOf_of hS).mp (by simpa using (interp_member hD).mp gy)
  have atY := (((interp_sEquals (S := S) hD hc hS hyR hσ hσ x).mp hy).2 y yIn).mp (by
    change y = Function.update e.evalEvar ⟨2⟩ y ⟨2⟩
    simp)
  have post := (interp_sAnd.mp ((((interp_sEquals (S := S) hD hc hS hR hσ hσ x).mp eq).2 y yIn).mp atY)).2
  have boolEq := ((interp_sEquals (S := B) (S' := S) hD hc hBool hS hβ hσ y).mp post).2 b hbS
  have g := ((interp_sEquals (S := B) hD hc hBool hR hβ hσ x).mp
    (((interp_equal hD).mp (hg e x gR) x).mpr inh)).2 b hbS
  have onVar := (interp_app_congr (interp_app_congr (φ := headP cmp) (ψ := lit (-1)) (ψ' := X)
    (e := e) (e' := e) (fun _ => Iff.rfl) (negOne e)) (ψ := lit 0) (fun _ => Iff.rfl) b).mp
    (g.mpr ((hfalse e b).mpr rfl))
  have apart := distinct_of_domainLiterals (c := fixedSem) (s := Srt.bool) (l := .bool false) (r := .bool true)
    (.inr (.inr ⟨hB, .inr ⟨rfl, rfl⟩⟩)) (sat_empty hI)
  exact (interpret_neg.mp (apart e b)) (interpret_conj.mpr ⟨(hfalse e b).mpr rfl, boolEq.mp onVar⟩)

theorem check_noModel (h : check k = true) (hI : I ⊧ᴵP Spec.specFull k) : False := by
  simp only [check, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨i, ax⟩, hi, ⟨f, cmp⟩, _, ⟨⟨⟨⟨⟨hp, ⟨ad, had, hform⟩⟩, ⟨d, hd, ⟨_, hr⟩, a, ha, hg⟩⟩, ⟨hI', hB'⟩⟩,
    ⟨_, ht, rfl⟩⟩, ⟨_, hB, rfl⟩⟩⟩ := h
  apply clash hI hI' hB' ht hB
  · rw [← hp]
    apply hI _ (specFull_of_mem (List.mem_append_right _ ?_))
    simp only [Spec.convSentences, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, hi, rfl⟩)))))
  · split at hform
    next =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hform
      rw [← hform.2]
      apply hI _ (specFull_of_mem (List.mem_append_left _ (List.mem_append_right _ ?_)))
      exact List.mem_map.mpr ⟨ad, List.mem_filter.mpr ⟨had, Option.isNone_iff_eq_none.mpr hform.1.2⟩, rfl⟩
    next => contradiction
  · rw [← hg]
    exact hI _ (.inr (.inl (.inl ⟨d, hd, hr, .inl ⟨rfl, _, _, ha, rfl⟩⟩)))

end
end KCore.TotalEnsuresConflict

namespace KCore.ConstructorEquationConflict
open ML KoreAML Faithful TieCheck HookEquationConflict

section
variable {k : Kore.Definition} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

omit [Inhabited M] in
private theorem stated_sound (hI : I ⊧ᴵP Spec.specFull k) {p : P} (h : stated k p = true) : I ⊧ᴵ p := by
  obtain ⟨it, hi, hp⟩ := List.any_eq_true.mp h
  exact of_decide_eq_true hp ▸ hI _ (specFull_of_mem (List.mem_append_left _ hi))

omit [Inhabited M] in
private theorem eqPat_sound (hI : I ⊧ᴵP Spec.specFull k) {row : Nat × Kore.Axiom} (h : row ∈ Spec.eqSpec k) :
    I ⊧ᴵ eqPat k row := by
  apply hI _ (specFull_of_mem (List.mem_append_right _ ?_))
  simp only [Spec.convSentences, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inl (.inr ⟨row, h, rfl⟩)))))

private theorem rowAt (hI : I ⊧ᴵP Spec.specFull k) {r : Image} (hr : NoModelCheck.declared k r.result = true)
    {a : Option String} (h : I ⊧ᴵ eqLaw r a) {x y : M} (hx : InS I r.arg x) (hy : InS I r.result y) :
    I.evalSymb (.symbol r.fn) y ↔
      match a with
      | none => GS I r.result r.gen [x] y
      | some c => GS I r.result (nullary r c) [] y := by
  have hD := defOK_of (sat_definedness (sat_empty hI))
  obtain ⟨σ, hS, hσ⟩ := carrier hI (show literalSortDeclared k r.result = true from hr)
  let e : Valuation M := ⟨fun i => if i = ⟨1⟩ then σ else x, val0.evalSvar⟩
  have hR : ∀ z, R.interpret I e z ↔ z = σ := fun _ => Iff.rfl
  have hy' := (interp_inhOf_of (S := sortP r.result) (e := val0) hS).mp hy
  have gy := (interp_inhOf_of hR).mpr hy'
  have gR : (sortGuard ⟨1⟩).interpret I e y := (interp_member hD).mpr (interp_sortsDomain.mpr hσ)
  have gx : ((⟨2⟩ : EVar) ∈∈ inhOf (sortP r.arg) : P).interpret I e y :=
    (interp_member hD).mpr ((inS_iff e).mpr hx)
  have topR := (interp_sTop hD (s := R) (by decide) _).mpr gy
  have rhsTop : (sTop (sortP r.result)).interpret I e y :=
    (interp_sTop hD (by rfl) _).mpr ((inS_iff e).mpr hy)
  have guards : (conjList (sortGuard ⟨1⟩ :: (if a.isNone then [(⟨2⟩ : EVar) ∈∈ inhOf (sortP r.arg)] else []))).interpret I e y := by
    cases a with
    | none => exact interp_sAnd.mpr ⟨gR, gx⟩
    | some => exact gR
  have q := (interp_equal hD).mp (h e y guards) y
  have eq := (interp_sImp.mp (q.mpr gy)).2 (interp_sAnd.mpr ⟨topR,topR⟩)
  have row := ((interp_sEquals (S := sortP r.result) hD (ceilLaw hI) hS hR hσ hσ y).mp eq).2 y hy'
  rw [interp_sAnd, and_iff_left rhsTop] at row
  cases a with
  | none => exact row.trans (interp_genPat_vars r.result r.gen e [⟨2⟩] y)
  | some c => exact row.trans (interp_genPat_vars r.result (nullary r c) e [] y)

private theorem different_noModel {r : Image} (hI : I ⊧ᴵP Spec.specFull k)
    (hr : NoModelCheck.declared k r.result = true) (row : I ⊧ᴵ eqLaw r none)
    (h : different k r = true) : False := by
  simp only [different, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, a, _, ⟨⟨ha, premises⟩, nonempty⟩⟩ := h
  have hD := defOK_of (sat_definedness (sat_empty hI))
  have sat := fun p hp => stated_sound hI (List.all_eq_true.mp premises p hp)
  obtain ⟨x, hx⟩ := nonempty_of hD (n := "Sort" ++ r.arg) (b := false) (stated_sound hI nonempty) (e := val0)
  have aFun := ConsEntail.funItem_entailed (N := r.result) (g := nullary r a) hD
    (fun p hp => sat p (List.mem_append_left _ hp))
  obtain ⟨y, hy, hay⟩ := fun_at hD aFun (xs := []) rfl (by simp)
  have hfy := (rowAt hI hr (ha ▸ eqPat_sound hI hj) hx hy).mpr ((hay y).mpr rfl)
  have hgy := (rowAt hI hr row hx hy).mp hfy
  have apart : I ⊧ᴵ ConsEntail.distPrem r.result (nullary r a) r.gen :=
    sat _ (List.mem_append_right _ (.head _))
  exact ConsEntail.dist_of_prem hD apart (xs := []) (ys := [x]) rfl rfl (by simp)
    (by intro i z s hz hs; change [r.arg][i]? = some s at hs; cases i with
        | zero => simp at hz hs; subst_vars; exact hx
        | succ i => simp at hz) hy ⟨(hay y).mpr rfl, hgy⟩

private theorem bound_unique {r : Image} {d : Spec.SymDecl} (hI : I ⊧ᴵP Spec.specFull k)
    (hr : NoModelCheck.declared k r.result = true) (hd : d ∈ Spec.symDecls k) (h : boundAt k r d = true)
    {a b : M} (ha : InS I r.result a) (hb : InS I r.result b)
    (fa : I.evalSymb (.symbol r.fn) a) (fb : I.evalSymb (.symbol r.fn) b) : a = b := by
  simp only [boundAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hf, hsort⟩, hR⟩, h1⟩, h2⟩, happ⟩, hguards⟩ := h
  obtain ⟨σ, hS, hσ⟩ := carrier hI (show literalSortDeclared k r.result = true from hr)
  let e : Valuation M := ⟨fun i => if i = ⟨1⟩ then σ else if i = ⟨2⟩ then a else b, val0.evalSvar⟩
  have hD := defOK_of (sat_definedness (sat_empty hI))
  have h := FunctionBound.atMostOne_of_function hI hd hf e
  dsimp only at h
  rw [hsort, hR, h1, h2, happ] at h
  have hσa := (interp_inhOf_of (S := sortP r.result) (e := val0) hS).mp ha
  have hσb := (interp_inhOf_of (S := sortP r.result) (e := val0) hS).mp hb
  apply h σ hσ hS hσ a hσa _ hσa hσb fa fb
  intro v hv
  have hm := List.mem_map_of_mem (f := guardOf (tableOf (Spec.functionBoundAxiom d).sortVars (Spec.functionBoundAxiom d).pattern)) (List.mem_eraseDups.mpr hv)
  rw [hguards] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h <;> rw [h]
  · exact (interp_member hD).mpr (interp_sortsDomain.mpr hσ)
  · exact (interp_member hD).mpr ((inS_iff e).mpr ha)
  · exact (interp_member hD).mpr ((inS_iff e).mpr hb)

private theorem same_noModel {r : Image} (hI : I ⊧ᴵP Spec.specFull k)
    (hr : NoModelCheck.declared k r.result = true) (row : I ⊧ᴵ eqLaw r none)
    (h : same k r = true) : False := by
  simp only [same, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hrInt, hi⟩, ⟨_, ht, rfl⟩⟩, premises⟩, d, hd, _, bound⟩ := h
  have hD := defOK_of (sat_definedness (sat_empty hI))
  have sat := fun p hp => stated_sound hI (List.all_eq_true.mp premises p hp)
  have hf := ConsEntail.funItem_entailed (N := r.result) (g := r.gen) hD
    (fun p hp => sat p (List.mem_append_left _ hp))
  have hinj := ConsEntail.injItem_entailed (N := r.result) (g := r.gen) hD sat
  obtain ⟨σ, hS, _⟩ := carrier hI (show literalSortDeclared k "Int" = true from hi)
  obtain ⟨z, hz, zero⟩ := intPoint hI ht 0 hS
  obtain ⟨u, hu, one⟩ := intPoint hI ht 1 hS
  have sorted {x : M} (hx : Inh I σ x) : InS I r.arg x := by
    rw [hrInt]; exact (interp_inhOf_of (S := S) hS).mpr hx
  have args {x : M} (hx : Inh I σ x) (i : Nat) (y : M) (s : String)
      (h1 : [x][i]? = some y) (h2 : r.gen.argSorts[i]? = some s) : InS I s y := by
    change [r.arg][i]? = some s at h2
    cases i with
    | zero => simp at h1 h2; subst_vars; exact sorted hx
    | succ => simp at h1
  obtain ⟨a, ha, ga⟩ := fun_at hD hf (xs := [z]) rfl (args hz)
  obtain ⟨b, hb, gb⟩ := fun_at hD hf (xs := [u]) rfl (args hu)
  have ab := bound_unique hI hr hd bound ha hb
    ((rowAt hI hr row (sorted hz) ha).mpr ((ga a).mpr rfl))
    ((rowAt hI hr row (sorted hu) hb).mpr ((gb b).mpr rfl))
  subst b
  have eq := inj_at hD hinj (xs := [z]) (ys := [u]) rfl rfl (args hz) (args hu)
    (fun m => (ga m).trans (gb m).symm)
  have zu := (List.cons.inj eq).1
  have hap := distinct_of_domainLiterals (c := fixedSem) (s := Srt.int) (l := .int 0) (r := .int 1)
    (.inl ⟨ht, 0, 1, by decide, by decide, by decide⟩) (sat_empty hI)
  exact (interpret_neg.mp (hap val0 z)) (interpret_conj.mpr ⟨(zero _ _).mpr rfl, (one _ _).mpr zu⟩)

theorem check_noModel (h : check k = true) (hI : I ⊧ᴵP Spec.specFull k) : False := by
  simp only [check, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨row, hi, r, _, ⟨⟨hp, hr⟩, h | h⟩⟩ := h
  · exact different_noModel hI hr (hp ▸ eqPat_sound hI hi) h
  · exact same_noModel hI hr (hp ▸ eqPat_sound hI hi) h

end
end KCore.ConstructorEquationConflict

namespace KCore.IdempotentHookConflict
open ML KoreAML Faithful TieCheck HookEquationConflict

theorem check_noModel {k : Kore.Definition} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (h : check k = true) (hI : I ⊧ᴵP Spec.specFull k) : False := by
  simp only [check, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨ad, had, ⟨f, _⟩, _, ⟨⟨⟨⟨⟨_, hkeep⟩, he⟩, ⟨d, hd, ⟨_, hr⟩, a, ha, hg⟩⟩, hs⟩,
    ⟨_, ht, rfl⟩⟩⟩ := h
  have eqLaw : I ⊧ᴵ law f := by
    rw [← he]
    apply hI _ (specFull_of_mem (List.mem_append_left _ (List.mem_append_right _ ?_)))
    exact List.mem_map.mpr ⟨ad, List.mem_filter.mpr ⟨had, Option.isNone_iff_eq_none.mpr hkeep⟩, rfl⟩
  have hookLaw : I ⊧ᴵ graph f := by
    rw [← hg]
    exact hI _ (.inr (.inl (.inl ⟨d, hd, hr, .inl ⟨rfl, _, _, ha, rfl⟩⟩)))
  have hD := defOK_of (sat_definedness (sat_empty hI))
  obtain ⟨σ, hS, hσ⟩ := carrier hI hs
  obtain ⟨one, ho, h1⟩ := intPoint hI ht 1 hS
  let e : Valuation M := ⟨fun i => if i = ⟨1⟩ then σ else one, val0.evalSvar⟩
  have hR : ∀ a, R.interpret I e a ↔ a = σ := fun _ => Iff.rfl
  have gR : (sortGuard ⟨1⟩).interpret I e one := (interp_member hD).mpr (interp_sortsDomain.mpr hσ)
  have gx : ((⟨2⟩ : EVar) ∈∈ inhOf S : P).interpret I e one :=
    (interp_member hD).mpr ((interp_inhOf_of hS).mpr ho)
  have inh := (interp_inhOf_of (e := e) hR).mpr ho
  have eq := ((interp_sEquals (S := S) hD (ceilLaw hI) hS hR hσ hσ one).mp
    (((interp_equal hD).mp (eqLaw e one (interp_sAnd.mpr ⟨gR, gx⟩)) one).mpr inh)).2 one ho
  have hg' := ((interp_sEquals (S := S) hD (ceilLaw hI) hS hR hσ hσ one).mp
    (((interp_equal hD).mp (hookLaw e one gR) one).mpr inh)).2 one ho
  have varEq : ∀ a, X0.interpret I e a ↔ (lit 1).interpret I e a := fun a => (h1 e a).symm
  have onLits := (interp_app_congr (interp_app_congr (φ := headP f) (e := e) (fun _ => Iff.rfl) varEq)
    varEq one).mp (eq.mpr rfl)
  have apart := distinct_of_domainLiterals (c := fixedSem) (s := Srt.int) (l := .int 0) (r := .int 1)
    (.inl ⟨ht, 0, 1, by decide, by decide, by decide⟩) (sat_empty hI)
  exact (interpret_neg.mp (apart e one)) (interpret_conj.mpr ⟨hg'.mp onLits, (h1 e one).mpr rfl⟩)

end KCore.IdempotentHookConflict

namespace KCore.TopFunctionConflict
open ML KoreAML Faithful TieCheck HookEquationConflict

/-- At argument 0 the top equation gives the application both integer literals 0 and 1.
The declaration's bound equates them, contradicting integer literal distinctness. -/
theorem check_noModel {k : Kore.Definition} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (h : check k = true) (hI : I ⊧ᴵP Spec.specFull k) : False := by
  simp only [check, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, row, hi, f, _, ⟨⟨⟨he, ⟨d, hd, ⟨_, hf⟩, hb⟩⟩, hs⟩, ⟨_, ht, rfl⟩⟩⟩ := h
  have eqLaw : I ⊧ᴵ equation f := by
    rw [← he]
    exact ConstructorEquationConflict.eqPat_sound hI hi
  have boundLaw : I ⊧ᴵ bound f := by
    rw [← hb]
    exact hI _ (Spec.specFull_functionBound hd hf)
  have hD := defOK_of (sat_definedness (sat_empty hI))
  have hc := ceilLaw hI
  obtain ⟨σ, hS, hσ⟩ := carrier hI (show literalSortDeclared k "Int" = true from hs)
  obtain ⟨zero, hz, h0⟩ := intPoint hI ht 0 hS
  obtain ⟨one, ho, h1⟩ := intPoint hI ht 1 hS
  let e : Valuation M := ⟨fun i => if i = ⟨1⟩ then σ else if i = ⟨4⟩ then one else zero, val0.evalSvar⟩
  have hR : ∀ a, R.interpret I e a ↔ a = σ := fun _ => Iff.rfl
  have gR : (sortGuard ⟨1⟩).interpret I e zero := (interp_member hD).mpr (interp_sortsDomain.mpr hσ)
  have gx {i : EVar} (hi : Inh I σ (e.evalEvar i)) : (i ∈∈ inhOf S : P).interpret I e zero :=
    (interp_member hD).mpr ((interp_inhOf_of hS).mpr hi)
  have mem {i : EVar} {p : P} (hi : Inh I σ (e.evalEvar i)) (hp : p.interpret I e (e.evalEvar i)) :
      (sIn S R (.evar i) p).interpret I e zero :=
    (interp_sIn (S := S) hD hc hS hR hσ hσ (fun _ ha => (interp_evar.mp ha) ▸ hi) _).mpr ⟨⟨_, rfl, hp⟩, hz⟩
  have atR := (interp_inhOf_of (e := e) hR).mpr hz
  have topR := (interp_sTop hD (s := R) (by decide) _).mpr atR
  have eq := ((interp_equal hD).mp (eqLaw e zero (interp_sAnd.mpr ⟨gR, interp_sAnd.mpr ⟨gx hz, gx hz⟩⟩)) zero).mpr atR
  have both := ((interp_sEquals (S := S) hD hc hS hR hσ hσ zero).mp ((interp_sImp.mp eq).2
    (interp_sAnd.mpr ⟨topR, interp_sAnd.mpr ⟨mem (i := ⟨2⟩) hz (p := X) rfl, topR⟩⟩))).2
  have result (a : M) (ha : Inh I σ a) : (headP f ⬝ X).interpret I e a := by
    have top : (sTop S).interpret I e a := (interp_sTop hD (by rfl) _).mpr ((interp_inhOf_of hS).mpr ha)
    exact (interp_app_congr (φ := headP f) (ψ := X0) (ψ' := X) (e := e) (e' := e)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) a).mp ((both a ha).mpr (interp_sAnd.mpr ⟨top, top⟩))
  have lim := ((interp_equal hD).mp (boundLaw e zero (interp_sAnd.mpr ⟨gR,
    interp_sAnd.mpr ⟨gx hz, interp_sAnd.mpr ⟨gx hz, gx ho⟩⟩⟩)) zero).mpr atR
  have same := (interp_sImp.mp lim).2 (interp_sAnd.mpr
    ⟨mem (i := ⟨2⟩) hz (result zero hz), mem (i := ⟨4⟩) ho (result one ho)⟩)
  have zo : zero = one := (((interp_sEquals (S := S) hD hc hS hR hσ hσ zero).mp same).2 zero hz).mp rfl
  have apart := distinct_of_domainLiterals (c := fixedSem) (s := Srt.int) (l := .int 0) (r := .int 1)
    (.inl ⟨ht, 0, 1, by decide, by decide, by decide⟩) (sat_empty hI)
  exact (interpret_neg.mp (apart e zero)) (interpret_conj.mpr ⟨(h0 e zero).mpr rfl, (h1 e zero).mpr zo⟩)

end KCore.TopFunctionConflict

/-- A text stopped by the contradiction check has no model on an inhabited AML carrier. -/
theorem KCore.NoModelCheck.contradiction_noModel {k : Kore.Definition} {M : Type} [Inhabited M]
    {I : ML.Interpretation KoreAML.Sym M} (h : contradiction k = true) : ¬ (I ⊧ᴵP Spec.specFull k) := by
  simp only [contradiction, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact TotalEnsuresConflict.check_noModel h
  · exact ConstructorEquationConflict.check_noModel h
  · exact HookEquationConflict.check_noModel h
  · exact IdempotentHookConflict.check_noModel h
  · exact TopFunctionConflict.check_noModel h
