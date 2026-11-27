/-
  KCore. A semantics with one function of two equations of different priorities, both applying at
  its one argument list with different results: `Γ` reads the priorities and has a model
  (`has_model`), while the theory read with each equation's premise only its own `requires` and
  patterns, as the text states them (`ΓFnText`), has none (`not_model_text`).

  The function `f : Int` has no argument and two clauses, `f() = 1` of priority 50 and `f() = 2` of
  priority 60. In `Γ` the second equation's premise negates the first clause, which applies, so it
  says nothing. Read without that negation, the two equations say that `f()` is both `1` and `2`,
  two distinct values of Int. The decidable facts are kernel decisions.
-/
import KcoreSpec.ModelHas
import KcoreSpec.ClauseEquationAt

set_option autoImplicit false
set_option maxRecDepth 100000

namespace KCore

namespace Faithful

namespace PrioTextWitness

open ML

/-! ## The theory with plain premises -/

/-- A clause's equation as the text states it: an `[owise]` clause's (priority 200) under the
negation of the clauses of a smaller priority (`prioEquation`, the premise kompile writes for
`[owise]`), every other clause's with its own premise (`clauseEquation`: its `requires` and its
patterns, no clause of a smaller priority negated). -/
def textEquation (c : Semantics) (f : Fn) (cl : Clause) : Kore.Sentence :=
  if cl.prio = 200 then prioEquation c f cl else clauseEquation c f cl

/-- The functions' equations as the text states them (`textEquation`). -/
def fnItemsText (c : Semantics) : List KoreAML.Item :=
  c.allFns.flatMap fun f => kernelItems (f.clauses.map (textEquation c f))

def ΓFnsText (c : Semantics) : Premises KoreAML.Sym := KoreAML.itemsPremises (fnItemsText c)

/-- `Γ` with the functions' equations read with plain premises (`ΓFnsText` in place of `ΓFns`). -/
def ΓFnText (c : Semantics) : Premises KoreAML.Sym :=
  ΓSig c ∪ ΓCons c ∪ ΓDomains c ∪ ΓColls c ∪ ΓFnsText c ∪ ΓRules c ∪ ΓFallback c

/-! ## The semantics -/

def kIds : CellIds := { sort := nRegSorts, opt := some (nRegSorts + 1), label := nRegSyms + 2, no := some (nRegSyms + 3) }

/-- The configuration `<k> K </k>` with the generated counter, as ordinary sorts, constructors
and subsorts: the top cell's, its fragment's, the `k` cell's and the counter's. -/
def cellSorts : List Srt := [Srt.top, Srt.topFrag, nRegSorts, nRegSorts + 1, Srt.counter, Srt.counterOpt]
def cellCtors : List CtorSig :=
  [⟨topLabel, [nRegSorts, Srt.counter], Srt.top⟩, ⟨topFragLabel, [nRegSorts + 1, Srt.counterOpt], Srt.topFrag⟩,
   ⟨nRegSyms + 2, [Srt.k], nRegSorts⟩, ⟨nRegSyms + 3, [], nRegSorts + 1⟩,
   ⟨counterLabel, [Srt.int], Srt.counter⟩, ⟨noCounter, [], Srt.counterOpt⟩]
def cellSubsorts : List (Srt × Srt) := [(nRegSorts, nRegSorts + 1), (Srt.counter, Srt.counterOpt)]

/-- The function `f`, numbered after the cell's symbols. -/
def fl : Sym := nRegSyms + 4

def v1 : GroundTerm := .dv Srt.int (.int 1)
def v2 : GroundTerm := .dv Srt.int (.int 2)

/-- `f() = 1`, priority 50. -/
def cl1 : Clause := { vars := [], pats := [], req := none, rhs := .dv Srt.int (.int 1), prio := 50, ens := none }
/-- `f() = 2`, priority 60. -/
def cl2 : Clause := { vars := [], pats := [], req := none, rhs := .dv Srt.int (.int 2), prio := 60, ens := none }

def fn : Fn := { label := fl, args := [], result := Srt.int, clauses := [cl1, cl2] }

def c : Semantics :=
  { lib := { sortsBelowKItem := [Srt.int] }
    sortNames := ["KCell", "KCellOpt"]
    symNames := ["LblisKCell", "LblisKCellOpt", "Lbl'-LT-'k'-GT-'", "LblnoKCell", "Lblf"]
    userSorts := cellSorts
    ctors := cellCtors
    fns := [fn]
    userSubsorts := cellSubsorts
    pgmSort := Srt.k
    rules := [] }

instance : OvlOK c := .of_nil rfl (by decide +kernel)

theorem okAll : c.okAll = true := by decide +kernel
theorem srReady : c.srReady = true := by decide +kernel
theorem idsOK : c.idsOK = true := by decide +kernel
theorem namesNumbered : NamesNumbered c := namesNumbered_spec (by decide +kernel)

theorem lookup_f : c.lookupFn fl = some fn := rfl

/-- `f()` is `1`: the clause of priority 50 applies, and no clause has a smaller priority. -/
theorem eval_f : Eval c fl [] (some v1) :=
  .clause (σ := []) lookup_f (List.mem_cons_self ..) (fun _ _ h => by simp [cl1] at h) .nil (fun _ h => by cases h) .top
    (fun cl' h _ hlt => by
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hlt (Nat.lt_irrefl _)
      · rw [List.mem_singleton.mp h] at hlt; exact absurd hlt (by decide)) rfl
    .dv (fun _ h => by simp [cl1] at h) .top

theorem hyp : Hyp c := by
  refine ⟨okAll, srReady, fun g hg vs hvs => ?_, fun g hg ht => ?_, fun g hg => ?_, fun g hg cl' hcl' => ?_,
    namesNumbered⟩
  · rw [List.mem_singleton.mp hg] at hvs ⊢
    have : vs = [] := by
      cases vs with
      | nil => rfl
      | cons v vs => obtain ⟨_, _, _, _, h⟩ := sortsOf_cons.mp hvs; cases h
    subst this
    exact ⟨_, eval_f⟩
  · rw [List.mem_singleton.mp hg] at ht; cases ht
  · rw [List.mem_singleton.mp hg]
    intro a b hp hprio
    have h0 : pairs fn.clauses = [(cl1, cl2)] := rfl
    rw [h0, List.mem_singleton] at hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact absurd hprio (by decide)
  · rw [List.mem_singleton.mp hg] at hcl'
    rcases List.mem_cons.mp hcl' with rfl | h
    · exact (matchIndependent_iff_noExs rfl).mpr fun vs σ σ' _ _ _ _ _ _ _ =>
        Or.inl ⟨rfl, rfl, rfl, rfl, fun i hi => (by simp [cl1, varOccs] at hi), fun t ht => (by simp [cl1] at ht)⟩
    · rw [List.mem_singleton.mp h]
      exact (matchIndependent_iff_noExs rfl).mpr fun vs σ σ' _ _ _ _ _ _ _ =>
        Or.inl ⟨rfl, rfl, rfl, rfl, fun i hi => (by simp [cl2, varOccs] at hi), fun t ht => (by simp [cl2] at ht)⟩

theorem hypSound : HypSound c :=
  ⟨okAll, srReady, namesNumbered, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, inferInstance⟩

set_option maxHeartbeats 1000000 in
theorem hypModel : Model.HypModel c :=
  ⟨hyp, hypSound, by decide +kernel, by decide +kernel, idsOK, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **`Γ c`, which reads the priorities, has a model.** -/
theorem has_model : ∃ (M : Type) (_ : Inhabited M) (I : ML.Interpretation KoreAML.Sym M), I ⊧ᴵP (Γ c ∪ Γstep c) :=
  Model.has_model hypModel (Semantics.rulesTop_of_isTop (by decide +kernel)) (openLaws_of_plain (by decide +kernel))

/-! ## `ΓFnText c` has no model -/

def item1 : KoreAML.Item := KoreAML.trAxiom [] [] ⟨0, "kernel", clauseAxiom c fn cl1⟩
def item2 : KoreAML.Item := KoreAML.trAxiom [] [] ⟨0, "kernel", clauseAxiom c fn cl2⟩

/-- The second clause's axiom in `Γ`: its premise negates the first clause. -/
def axC : Kore.Axiom :=
  { sortVars := [KoreAML.Rv]
    pattern := .implies KoreAML.R
      (competingPremise c (fn.args.map c.sortName) [exclusion c fn cl1 (canonClausePres cl1)] none [])
      (clauseConcl c fn cl2)
    attributes := [] }

def item2C : KoreAML.Item := KoreAML.trAxiom [] [] ⟨0, "kernel", axC⟩

def restItems : List KoreAML.Item :=
  c.sortPreds.flatMap fun f => kernelItems (fnEquationsK c f)

theorem fnItems_eq : fnItems c = [item1, item2C] ++ restItems := rfl

theorem fnItemsText_eq : fnItemsText c = [item1, item2] ++ restItems := rfl

theorem table_eq : KoreAML.tableOf axC.sortVars axC.pattern =
    KoreAML.tableOf (clauseAxiom c fn cl2).sortVars (clauseAxiom c fn cl2).pattern := by decide +kernel

theorem free_eq : (axC.sortVars.map KoreAML.sortVarKey ++ KoreAML.freeOf [] axC.pattern).eraseDups =
    ((clauseAxiom c fn cl2).sortVars.map KoreAML.sortVarKey ++
      KoreAML.freeOf [] (clauseAxiom c fn cl2).pattern).eraseDups := by decide +kernel

/-- The second clause's axiom with its own premise implies its axiom in `Γ`, whose premise is
stronger. -/
theorem item2C_of {M : Type} {I : Interpretation KoreAML.Sym M} (hD : KoreAML.DefOK I) (h : I ⊧ᴵ item2.pat) :
    I ⊧ᴵ item2C.pat := by
  intro e m
  have h1 := h e m
  unfold item2 KoreAML.trAxiom at h1
  unfold item2C KoreAML.trAxiom
  dsimp only at h1 ⊢
  rw [table_eq, free_eq]
  have hs : KoreAML.sortOf [] axC.pattern = KoreAML.sortOf [] (clauseAxiom c fn cl2).pattern := rfl
  rw [hs]
  rw [interpret_impl] at h1 ⊢
  intro hg
  have h2 := h1 hg
  rw [KoreAML.interp_equal hD] at h2 ⊢
  intro a
  have h3 := h2 a
  generalize KoreAML.tableOf (clauseAxiom c fn cl2).sortVars (clauseAxiom c fn cl2).pattern = tb at h3 ⊢
  unfold axC
  unfold clauseAxiom at h3
  dsimp only at h3 ⊢
  rw [KoreAML.tr, KoreAML.interp_sImp] at h3 ⊢
  refine ⟨fun h' => h'.1, fun ha => ⟨ha, fun hL => (h3.mpr ha).2 ?_⟩⟩
  unfold competingPremise at hL
  rw [tr_and2, KoreAML.interp_sAnd] at hL
  exact hL.2

theorem defOK_text {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP ΓFnText c) : KoreAML.DefOK I :=
  KoreAML.defOK_of fun x => hI _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, rfl⟩))))))))

theorem text_item {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP ΓFnText c) {it : KoreAML.Item}
    (h : it ∈ fnItemsText c) : I ⊧ᴵ it.pat :=
  hI _ (Or.inl (Or.inl (Or.inr (Or.inl ⟨it, h, rfl⟩))))

/-- A model of `ΓFnText c` is a model of `Γ c`. -/
theorem gamma_of_text {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP ΓFnText c) : I ⊧ᴵP Γ c := by
  intro φ hφ
  rcases hφ with ((((((h | h) | h) | h) | h) | h) | h)
  · exact hI φ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
  · exact hI φ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact hI φ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact hI φ (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · rcases h with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩
    · rw [fnItems_eq] at hit
      rcases List.mem_append.mp hit with hit | hit
      · rcases List.mem_cons.mp hit with rfl | hit
        · exact text_item hI (by rw [fnItemsText_eq]; exact List.mem_cons_self ..)
        rcases List.mem_cons.mp hit with rfl | hit
        · exact item2C_of (defOK_text hI)
            (text_item hI (by rw [fnItemsText_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        · cases hit
      · exact text_item hI (by rw [fnItemsText_eq]; exact List.mem_append_right _ hit)
    · exact hI _ (Or.inl (Or.inl (Or.inr (Or.inr ⟨x, rfl⟩))))
  · exact hI φ (Or.inl (Or.inr h))
  · exact hI φ (Or.inr h)

theorem v1_sort : c.sortOf v1 = some Srt.int := by decide +kernel
theorem v2_sort : c.sortOf v2 = some Srt.int := by decide +kernel
theorem genWf_ok : genWf c = true := by decide +kernel
theorem int_apart : apartSort c Srt.int = true := by decide +kernel

/-- **`ΓFnText c` has no model**: its two equations say that `f()` is `1` and that it is `2`. -/
theorem not_model_text : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), ¬ (I ⊧ᴵP ΓFnText c) := by
  intro M _ I hI'
  have hI := gamma_of_text hI'
  have htr := (sortCtx_of_all (Semantics.sortedOK_of_okAll okAll (Semantics.ovlPatsOK_of_ovlCase (OvlOK.ovlCase inferInstance))) srReady (OvlOK.ovlCase inferInstance)).trans
  have heq1 := clause_eq hI namesNumbered htr lookup_f (cl := cl1) (List.mem_cons_self ..) rfl rfl rfl (ws := [])
    (by decide +kernel) (σ' := []) (fun _ _ h => by simp [cl1] at h) .nil rfl (by decide +kernel)
    (fun _ h => by simp [cl1] at h) (fun _ h => by cases h) (fun _ h => by simp [cl1, varOccs] at h)
    (fun _ h => by simp [cl1] at h)
    (r := some v1) (fun v hv => by cases hv; exact v1_sort) (fun _ _ _ _ h => by cases h)
    (fun tbl e _ => right_iff hI namesNumbered (lookupFn_spec lookup_f).1 (fun v hv => by cases hv; exact v1_sort)
      (fun m => by
        show (KoreAML.tr ⟨tbl, []⟩ (GroundTerm.kore c v1)).interpret I e m ↔ (den c v1).interpret I e m
        rfl)
      (fun t ht => by simp [cl1] at ht))
  have hax2 : I ⊧ᴵ item2.pat :=
    text_item hI' (by rw [fnItemsText_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have heq2 := clause_eq_ax hI namesNumbered htr lookup_f (cl := cl2) hax2 (ws := [])
    (by decide +kernel) (σ' := []) (fun _ _ h => by simp [cl2] at h) .nil rfl (by decide +kernel)
    (fun _ h => by simp [cl2] at h) (fun _ h => by cases h) (fun _ h => by simp [cl2, varOccs] at h)
    (fun _ h => by simp [cl2] at h)
    (r := some v2) (fun v hv => by cases hv; exact v2_sort) (fun _ _ _ _ h => by cases h)
    (fun tbl e _ => right_iff hI namesNumbered (lookupFn_spec lookup_f).1 (fun v hv => by cases hv; exact v2_sort)
      (fun m => by
        show (KoreAML.tr ⟨tbl, []⟩ (GroundTerm.kore c v2)).interpret I e m ↔ (den c v2).interpret I e m
        rfl)
      (fun t ht => by simp [cl2] at ht))
  have he : elemOf c I v1 = elemOf c I v2 := by
    have h1 := (elemOf_spec hI v1_sort KoreAML.val0).1
    have h2 := (elemOf_spec hI v2_sort KoreAML.val0).1
    have := (heq2 KoreAML.val0 (elemOf c I v1)).mp ((heq1 KoreAML.val0 _).mpr ((h1 _).mpr rfl))
    exact (h2 _).mp this
  have := values_apart hI genWf_ok htr int_apart v1_sort v2_sort he
  exact absurd this (by decide)

end PrioTextWitness


end Faithful

end KCore
