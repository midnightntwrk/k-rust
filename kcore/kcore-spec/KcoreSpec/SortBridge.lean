/-
  KCore. The bridge between the sort elements of a model and the ground sorts of the text.

  The sorted step (`SortedStep`) quantifies over the elements of `⟦Sort⟧`; the per-sort closures
  (`Spec.closureSchema`) are stated at the ground sorts of the text (`Spec.groundSort`). The bridge
  says the two range over the same things, in a model of two signature sentences of
  `Theory.ofDefinition`, both in spec (`Spec.specSentences` keeps the signature as it is):
  - `sortConstantItem d` (G-sort) for each declared sort `d`: applied to sort elements, one per
    parameter, the constructor denotes one element, and it is a sort;
  - `sortsItem ds` (G-sorts): `⟦Sort⟧` is the least set closed under the declared constructors.

  `Denotes I S σ`: the translation of the sort `S` denotes the one element `σ`, at every table and
  valuation (the shape `SortedStep.nextArity_of_codomain` reads).
  - `GroundIsSort I ds`: every ground sort of the text denotes one element, a sort. It discharges
    `IsSort` at `groundSort` sorts.
  - `SortIsGround I ds`: every sort element is denoted by a ground sort of the text.

  The bridge is derivable (`bridge`, and `bridge_of_specFull` in a model of the text's theory): no
  sentence is missing from spec.

  A condition on the text, not a sentence: `ParamsDistinct ds`, each declared sort's parameters
  pairwise distinct. `sortConstantItem` reads a parameter by its index in the parameter table
  (`VarTable.idxOf`), so a declaration `C{a, a}` states its constructor's value on the diagonal
  only.
-/
import KcoreSpec.SortedStep
import KcoreSpec.FaithfulNeg
import KcoreSpec.TieUnion

set_option autoImplicit false

namespace KCore.SortBridge

open ML KoreAML
open KCore.Spec (groundSort groundSorts)
open KCore.Faithful (All2 AppE interp_appList interp_appList_sing)

variable {M : Type}

/-- The translation of the sort `S` denotes the one element `σ`, at every table and valuation. -/
def Denotes (I : Interpretation KoreAML.Sym M) (S : Kore.KSort) (σ : M) : Prop :=
  ∀ (t : VarTable) (e : Valuation M) (a : M), (trSort t S).interpret I e a ↔ a = σ

/-- Every ground sort of the text denotes one element, and it is a sort. -/
def GroundIsSort (I : Interpretation KoreAML.Sym M) (ds : List SortDecl) : Prop :=
  ∀ S, groundSort ds S = true → ∃ σ, IsSort I σ ∧ Denotes I S σ

/-- Every sort element is denoted by a ground sort of the text. -/
def SortIsGround (I : Interpretation KoreAML.Sym M) (ds : List SortDecl) : Prop :=
  ∀ σ, IsSort I σ → ∃ S, groundSort ds S = true ∧ Denotes I S σ

/-- Each declared sort's parameters are pairwise distinct. -/
def ParamsDistinct (ds : List SortDecl) : Prop :=
  ∀ d ∈ ds, (d.params.map sortVarKey).Nodup

/-- **The bridge**, as a statement (`bridge_holds` proves it): in a model that states definedness, of the G-sort
sentence of each declared sort and of the G-sorts sentence, the sort elements are exactly what the
ground sorts of the text denote. -/
def Bridge (I : Interpretation KoreAML.Sym M) (ds : List SortDecl) : Prop :=
  DefOK I → ParamsDistinct ds → (∀ d ∈ ds, I ⊧ᴵ (sortConstantItem d).pat) →
    (I ⊧ᴵ (sortsItem ds).pat) → GroundIsSort I ds ∧ SortIsGround I ds

/-! ## The proof -/

variable {I : Interpretation KoreAML.Sym M}

theorem all2_of_get {α β : Type} {R : α → β → Prop} (xs : List α) : ∀ (ys : List β),
    xs.length = ys.length → (∀ (i : Nat) (a : α) (b : β), xs[i]? = some a → ys[i]? = some b → R a b) →
      All2 R xs ys := by
  induction xs with
  | nil =>
    intro ys h _
    cases ys with
    | nil => exact .nil
    | cons _ _ => simp at h
  | cons a xs ih =>
    intro ys h hr
    cases ys with
    | nil => simp at h
    | cons b ys =>
      exact .cons (hr 0 a b rfl rfl) (ih ys (by simpa using h) fun i a' b' ha hb =>
        hr (i + 1) a' b' (by simpa using ha) (by simpa using hb))

theorem All2.right {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs →
    ∀ b ∈ bs, ∃ a ∈ as, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons h hs, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨a, ha, hr⟩ := All2.right hs b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem All2.map_left {α β γ : Type} {R : α → β → Prop} {Q : γ → β → Prop} {f : α → γ}
    (hf : ∀ a b, R a b → Q (f a) b) : ∀ {as : List α} {bs : List β}, All2 R as bs → All2 Q (as.map f) bs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (hf _ _ h) (All2.map_left hf hs)

theorem trSortApp_eq (t : VarTable) : ∀ (ss : List Kore.KSort) (acc : P),
    trSortApp t acc ss = appList acc (ss.map (trSort t))
  | [], _ => rfl
  | s :: ss, acc => by rw [trSortApp, List.map_cons, appList, trSortApp_eq t ss]

/-- The G-sort sentence of a declaration with distinct parameters: applied to sort elements, one
per parameter, the constructor denotes one element, and it is a sort. -/
theorem ctor_one [Inhabited M] (hD : DefOK I) {d : SortDecl} (hnd : (d.params.map sortVarKey).Nodup)
    (h : I ⊧ᴵ (sortConstantItem d).pat) (σs : List M) (hlen : σs.length = d.params.length)
    (hs : ∀ σ ∈ σs, IsSort I σ) :
    ∃ y, IsSort I y ∧ ∀ m, (∃ a, I.evalSymb (.sort d.name) a ∧ AppE I a σs m) ↔ m = y := by
  let e : Valuation M := ⟨fun x => σs[x.val - 1]?.getD default, fun _ _ => False⟩
  have he : ∀ i (hi : i < d.params.length),
      e.evalEvar ((paramTable d.params).ev (sortVarKey d.params[i])) = σs[i]'(hlen ▸ hi) := by
    intro i hi
    have hidx : (d.params.map sortVarKey).idxOf (sortVarKey d.params[i]) = i := by
      have := hnd.idxOf_getElem i (by simpa using hi)
      simpa using this
    have hi' : i < σs.length := hlen ▸ hi
    simp [e, VarTable.ev, VarTable.index, paramTable, hidx, hi']
  have h1 := h e default
  unfold sortConstantItem at h1
  dsimp only at h1
  have h2 := interp_guarded h1 ?_
  · rw [interp_sExists] at h2
    obtain ⟨a, ha, hq⟩ := h2
    rw [interp_member hD, interp_inhOf] at ha
    rw [interp_equal hD] at hq
    obtain ⟨s0, hs0, hin⟩ := ha
    simp only [Function.update_same, interp_sym] at hs0 hin
    refine ⟨a, ⟨s0, hs0, hin⟩, fun m => ?_⟩
    have hq' := hq m
    rw [interp_appList_sing _ _ σs] at hq'
    · simp only [interp_evar, Function.update_same] at hq'
      exact hq'
    · refine all2_of_get _ _ (by simp [hlen]) fun i φ x hφ hx => ?_
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      have hi' : i < d.params.length := hlen ▸ hi
      rw [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some] at hφ
      cases Option.some.inj hφ
      intro m'
      have hne : (paramTable d.params).ev (sortVarKey d.params[i]) ≠ (⟨d.params.length + 1⟩ : EVar) := by
        have hidx : (d.params.map sortVarKey).idxOf (sortVarKey d.params[i]) = i := by
          have := hnd.idxOf_getElem i (by simpa using hi')
          simpa using this
        intro hc
        have := congrArg EVar.val hc
        simp [VarTable.ev, VarTable.index, paramTable, hidx] at this
        omega
      simp only [interp_evar, Function.update_noteq hne, he i hi']
  · intro w hw
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hw
    rw [SortedStep.interp_sortGuard hD]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
    rw [he i hi]
    exact hs _ (List.getElem_mem _)

section
variable [Inhabited M] (hD : DefOK I) {ds : List SortDecl} (hnd : ParamsDistinct ds)
  (hc : ∀ d ∈ ds, I ⊧ᴵ (sortConstantItem d).pat)
include hD hnd hc

set_option linter.unusedSectionVars false in
mutual
  theorem ground_sort : ∀ S, groundSort ds S = true → ∃ σ, IsSort I σ ∧ Denotes I S σ
    | .var _, h => by simp [groundSort] at h
    | .ctor c args, h => by
      rw [groundSort, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨⟨d, hd, hnl⟩, hg⟩ := h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hnl
      obtain ⟨σs, hlen, hσs, hall⟩ := ground_sorts args hg
      obtain ⟨y, hy, hone⟩ := ctor_one hD (hnd d hd) (hc d hd) σs (by omega) hσs
      refine ⟨y, hy, fun t e a => ?_⟩
      rw [trSort, trSortApp_eq, interp_appList_sing _ _ σs (All2.map_left (fun S σ h m => h t e m) hall),
        ← hone a, ← hnl.1]
      rfl
  theorem ground_sorts : ∀ ss, groundSorts ds ss = true →
      ∃ σs : List M, σs.length = ss.length ∧ (∀ σ ∈ σs, IsSort I σ) ∧ All2 (Denotes I) ss σs
    | [], _ => ⟨[], rfl, by simp, .nil⟩
    | s :: ss, h => by
      rw [groundSorts, Bool.and_eq_true] at h
      obtain ⟨σ, hσ, hden⟩ := ground_sort s h.1
      obtain ⟨σs, hlen, hσs, hall⟩ := ground_sorts ss h.2
      refine ⟨σ :: σs, by simp [hlen], ?_, .cons hden hall⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hσ
      · exact hσs x hx
end

/-- Every ground sort of the text denotes one element, a sort: from the G-sort sentences. -/
theorem groundIsSort : GroundIsSort I ds := fun S h => ground_sort hD hnd hc S h

/-- Every sort element is denoted by a ground sort of the text: from the G-sorts sentence (the
least set closed under the constructors) and the G-sort sentences. -/
theorem sortIsGround (hs : I ⊧ᴵ (sortsItem ds).pat) : SortIsGround I ds := by
  intro σ hσ
  let e : Valuation M := ⟨fun _ => default, fun _ _ => False⟩
  have h1 := hs e default
  unfold sortsItem at h1
  dsimp only at h1
  rw [interp_equal hD] at h1
  have h2 := (h1 σ).mp (interp_sortsDomain.mpr hσ)
  simp only [Pattern.interpret] at h2
  refine (h2 (fun σ => IsSort I σ ∧ ∃ S, groundSort ds S = true ∧ Denotes I S σ) ?_).2
  intro m hm
  obtain ⟨φ, hφ, hm⟩ := TieUnion.interp_disjList.mp hm
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ
  obtain ⟨a, ha, bs, hbs, happ⟩ := (interp_appList _ _ _).mp hm
  have hB : ∀ b ∈ bs, IsSort I b ∧ ∃ S, groundSort ds S = true ∧ Denotes I S b := by
    intro b hb
    obtain ⟨ψ, hψ, hr⟩ := All2.right hbs b hb
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hψ
    simp only [Pattern.interpret] at hr
    exact hr
  have hSs : ∀ (bs : List M), (∀ b ∈ bs, IsSort I b ∧ ∃ S, groundSort ds S = true ∧ Denotes I S b) →
      ∃ Ss : List Kore.KSort, groundSorts ds Ss = true ∧ All2 (Denotes I) Ss bs := by
    intro bs
    induction bs with
    | nil => exact fun _ => ⟨[], rfl, .nil⟩
    | cons b bs ih =>
      intro h
      obtain ⟨S, hS, hden⟩ := (h b (List.mem_cons_self ..)).2
      obtain ⟨Ss, hSs, hall⟩ := ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
      exact ⟨S :: Ss, by rw [groundSorts, hS, hSs]; rfl, .cons hden hall⟩
  obtain ⟨Ss, hSs, hall⟩ := hSs bs hB
  have hlen : d.params.length = Ss.length := by
    have h1 := All2.length hbs
    have h2 := All2.length hall
    simp at h1; omega
  have hg : groundSort ds (.ctor ⟨⟨d.name⟩⟩ Ss) = true := by
    rw [groundSort, Bool.and_eq_true, List.any_eq_true]
    exact ⟨⟨d, hd, by simp [hlen]⟩, hSs⟩
  obtain ⟨y, hy, hden⟩ := ground_sort hD hnd hc _ hg
  have hmy : m = y := by
    rw [← hden [] e m, trSort, trSortApp_eq, interp_appList]
    exact ⟨a, ha, bs, All2.map_left (fun S σ h => (h [] e σ).mpr rfl) hall, happ⟩
  exact ⟨hmy ▸ hy, _, hg, hmy ▸ hden⟩

/-- **The bridge.** -/
theorem bridge (hs : I ⊧ᴵ (sortsItem ds).pat) : GroundIsSort I ds ∧ SortIsGround I ds :=
  ⟨groundIsSort hD hnd hc, sortIsGround hD hnd hc hs⟩

end

theorem bridge_holds [Inhabited M] (ds : List SortDecl) : Bridge I ds :=
  fun hD hnd hc hs => bridge hD hnd hc hs

/-- **The bridge in the text's theory**: in a model of `Spec.specFull k`, where each declared sort's
parameters are distinct, the sort elements are exactly what the ground sorts of the text denote.
Both sentences read are the signature's (`Spec.specSentences`); none is missing from spec. -/
theorem bridge_of_specFull [Inhabited M] {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k)
    (hnd : ParamsDistinct k.sortDecls) : GroundIsSort I k.sortDecls ∧ SortIsGround I k.sortDecls := by
  have hD : DefOK I := defOK_of fun x => hI _ (Or.inl (Or.inr ⟨x, rfl⟩))
  have hsig : ∀ it ∈ (Theory.ofDefinition k).signature, I ⊧ᴵ it.pat := fun it hit =>
    hI _ (Or.inl (Or.inl ⟨it, List.mem_append_left _
      (by unfold Spec.specSentences; exact List.mem_append_left _ hit), rfl⟩))
  refine bridge hD hnd (fun d hd => hsig _ ?_) (hsig _ ?_)
  · simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨d, hd, rfl⟩))))))
  · simp only [Theory.ofDefinition, List.mem_append, List.mem_singleton]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr trivial))))

end KCore.SortBridge
