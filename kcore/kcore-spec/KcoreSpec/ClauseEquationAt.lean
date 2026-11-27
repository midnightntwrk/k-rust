import KcoreSpec.FaithfulStep

set_option autoImplicit false
set_option maxRecDepth 100000

namespace KCore.Faithful.PrioTextWitness

open ML

/-! ## A clause's equation, read from its axiom

`clause_eq` (FaithfulStep.lean) with the clause's axiom `clauseAxiom` given as a hypothesis in place
of its membership in `Γ`'s functions (`lowerClauses fn cl = []`). Its proof is `clause_eq`'s. -/

section
variable {c : Semantics} {M : Type} {I : Interpretation KoreAML.Sym M}
open KoreAML (DefOK Inh IsSort Closed KGround VarKey VarTable)

theorem clause_eq_ax [Inhabited M] (hI : I ⊧ᴵP Γ c) [OvlOK c] (hnn : NamesNumbered c)
    (htr : ∀ a b d, (a, b) ∈ c.subsorts → (b, d) ∈ c.subsorts → (a, d) ∈ c.subsorts)
    {f : Sym} {fn : Fn} (hfn : c.lookupFn f = some fn) {cl : Clause}
    (hax : I ⊧ᴵ (KoreAML.trAxiom [] [] ⟨0, "kernel", clauseAxiom c fn cl⟩).pat) {ws : List GroundTerm} (hws : c.sortsOf ws = some fn.args)
    {σ' : Subst} (hσ' : c.WellSorted cl.vars σ') (hmatch : PatVals c σ' cl.pats ws)
    (hplain : plainPats c cl.pats = true) (hpats : sortsOfTerms c.patCtxAll cl.vars cl.pats = some fn.args)
    (hbinds : ∀ i < cl.vars.length, i ∈ varOccsList cl.pats)
    (hreqv : ∀ t, cl.req = some t → ∀ i ∈ varOccs t, i < cl.vars.length)
    (hrhsv : ∀ i ∈ varOccs cl.rhs, i < cl.vars.length)
    (hensv : ∀ t, cl.ens = some t → ∀ i ∈ varOccs t, i < cl.vars.length)
    {r : Option GroundTerm} (hr : ∀ v, r = some v → c.sortOf v = some fn.result)
    (ihreq : ∀ (tbl : VarTable) (e : Valuation M), Agrees c I tbl (canonVars c cl.vars) σ' e →
      ∀ t, cl.req = some t → ∀ m, (KoreAML.tr ⟨tbl, []⟩ (Term.kore c (canonVars c cl.vars) t)).interpret I e m ↔
        (den c (bool true)).interpret I e m)
    (ihrhs : ∀ (tbl : VarTable) (e : Valuation M), Agrees c I tbl (canonVars c cl.vars) σ' e →
      ∀ m, (KoreAML.tr ⟨tbl, []⟩ (clauseRight c fn cl)).interpret I e m ↔ Res c I e r m)
    (e0 : Valuation M) (m : M) :
    (KoreAML.den (symApp c f (GroundTerm.koreList c ws))).interpret I e0 m ↔ Res c I e0 r m := by
  obtain ⟨hfnm, hlab⟩ := lookupFn_spec hfn
  subst hlab
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  have hnum := hnn.2.2 fn hfnm
  obtain ⟨σr, hσr1, hσr2⟩ := sortSing hI (hnum fn.result (List.mem_cons_self ..))
  obtain ⟨σB, hσB1, hσB2⟩ := sortSing hI (bool_numbered (c := c))
  rw [sortName_bool] at hσB1
  have hlen : ws.length = fn.args.length := sortsOf_length hws
  have hplen : (Term.koreList c (canonVars c cl.vars) cl.pats).length = (fn.args.map c.sortName).length := by
    rw [koreList_length, List.length_map]; exact sortsOfTerms_length hpats
  let vs := canonVars c cl.vars
  let l := (fn.args.map c.sortName).zip (Term.koreList c vs cl.pats)
  let tbl : VarTable := KoreAML.tableOf (clauseAxiom c fn cl).sortVars (clauseAxiom c fn cl).pattern
  let e' : Valuation M := valOf tbl (clauseVal c I σr fn.args.length cl.vars.length ws σ')
  have hvarsP : ∀ k, k ∈ KoreAML.varsOf (KoreAML.argsConj 0 l) → k ∈ tbl := fun k hk => by
    refine List.mem_eraseDups.mpr (List.mem_append_right _ ?_)
    unfold clauseAxiom; dsimp only
    rw [KoreAML.varsOf]; unfold clausePrem premise
    rw [KoreAML.varsOf, KoreAML.varsOfList, KoreAML.varsOfList, KoreAML.varsOfList]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ hk))))
  have hRmem : VarKey.sortVar "R" ∈ tbl :=
    List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨KoreAML.Rv, List.mem_singleton_self _, rfl⟩))
  have hXmem : ∀ j s, (fn.args.map c.sortName)[j]? = some s →
      VarKey.evar ("X" ++ toString j) (KoreAML.srt s) ∈ tbl := fun j s hj => by
    have hjl : j < (Term.koreList c vs cl.pats).length := by
      rw [hplen]; exact (List.getElem?_eq_some_iff.mp hj).1
    have hl : l[j]? = some (s, (Term.koreList c vs cl.pats)[j]) :=
      List.getElem?_zip_eq_some.mpr ⟨hj, List.getElem?_eq_getElem hjl⟩
    have := varsOf_argsConj_X l 0 j s _ hl
    rw [Nat.zero_add] at this
    exact hvarsP _ this
  have hVmem : ∀ i, i < cl.vars.length → canonKey c cl.vars i ∈ tbl := fun i hi => by
    have h1 := varsOf_koreList c vs cl.pats (hbinds i hi)
    obtain ⟨p', hp', hk⟩ := varsOfList_mem h1
    have hp'' : p' ∈ l.map Prod.snd := by
      rw [List.map_snd_zip (Nat.le_of_eq hplen)]; exact hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp''
    exact hvarsP _ (varsOf_argsConj_pat l 0 hq hk)
  have hRv : ∀ a, (KoreAML.trSort tbl KoreAML.R).interpret I e' a ↔ a = σr := fun a => by
    rw [trSort_R, KoreAML.interp_evar, valOf_ev hRmem]; rfl
  have hXv : ∀ j s w, (fn.args.map c.sortName)[j]? = some s → ws[j]? = some w →
      e'.evalEvar (tbl.ev (.evar ("X" ++ toString j) (KoreAML.srt s))) = elemOf c I w := fun j s w hj hw => by
    have hjn : j < fn.args.length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
    rw [valOf_ev (hXmem j s hj)]
    simp only [clauseVal]
    rw [xIdx_eq hjn]
    dsimp only
    rw [List.getD_eq_getElem?_getD, hw]; rfl
  have hVv : ∀ i, i < cl.vars.length → e'.evalEvar (tbl.ev (canonKey c cl.vars i)) =
      (match σ'.lookup i with | some v => elemOf c I v | none => default) := fun i hi => by
    rw [valOf_ev (hVmem i hi), canonKey_eq c hi]
    simp only [clauseVal]
    rw [xIdx_var, varIdx_eq hi]
    try rfl
  have hvsort : ∀ i, i < cl.vars.length → ∃ v, σ'.lookup i = some v ∧ c.sortOf v = some (cl.vars.getD i 0) :=
    fun i hi => hσ' i _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl)
  have hag : Agrees c I tbl vs σ' e' := fun i v hi hl m => by
    rw [canonVars_length] at hi
    show m = e'.evalEvar (tbl.ev (canonKey c cl.vars i)) ↔ _
    rw [hVv i hi, hl]
    obtain ⟨w, hw, hsw⟩ := hvsort i hi
    rw [hl] at hw; cases hw
    exact ((elemOf_spec hI hsw e').1 m).symm
  have hargsort : ∀ j s w, (fn.args.map c.sortName)[j]? = some s → ws[j]? = some w →
      ∃ a, s = c.sortName a ∧ c.sortOf w = some a := fun j s w hj hw => by
    rw [List.getElem?_map] at hj
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨w', hw', hsw'⟩ := sortsOf_get hws ha
    rw [hw] at hw'; cases hw'
    exact ⟨a, rfl, hsw'⟩
  have hfree : ∀ k, k ∈ KoreAML.freeOf [] (clauseAxiom c fn cl).pattern →
      (∃ j s, (fn.args.map c.sortName)[j]? = some s ∧ k = .evar ("X" ++ toString j) (KoreAML.srt s)) ∨
        ∃ i, i < cl.vars.length ∧ k = canonKey c cl.vars i := fun k hk => by
    unfold clauseAxiom at hk; dsimp only at hk
    rw [KoreAML.freeOf] at hk
    rcases List.mem_append.mp hk with hk | hk
    · unfold clausePrem premise at hk
      rw [KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOfList] at hk
      simp only [List.append_nil, List.mem_append] at hk
      rcases hk with hk | hk
      · cases hq : cl.req with
        | none =>
          rw [hq] at hk; simp only [Option.map_none, reqPat] at hk; rw [KoreAML.freeOf] at hk; cases hk
        | some t =>
          rw [hq] at hk; simp only [Option.map_some, reqPat] at hk
          rw [KoreAML.freeOf] at hk
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨i, hi, rfl⟩ := freeOf_kore c vs t hk
            exact Or.inr ⟨i, hreqv t hq i hi, rfl⟩
          · rw [KoreAML.freeOf] at hk; cases hk
      · rcases freeOf_argsConj l 0 hk with ⟨n, s, p, hn, rfl⟩ | ⟨q, hq, hk⟩
        · exact Or.inl ⟨n, s, (List.getElem?_zip_eq_some.mp hn).1, by rw [Nat.zero_add]⟩
        · have hq2 := (List.of_mem_zip (a := q.1) (b := q.2) hq).2
          obtain ⟨i, hi, rfl⟩ := freeOf_koreList c vs cl.pats (mem_freeOfList hq2 hk)
          exact Or.inr ⟨i, varOccsList_lt cl.pats hpats i hi, rfl⟩
    · unfold clauseConcl at hk
      rw [KoreAML.freeOf] at hk
      rcases List.mem_append.mp hk with hk | hk
      · rw [freeOf_symApp] at hk
        obtain ⟨n, s, hn, rfl⟩ := freeOf_callX _ 0 hk
        exact Or.inl ⟨n, s, hn, by rw [Nat.zero_add]⟩
      · obtain ⟨i, hi, rfl⟩ := freeOf_clauseConclRight hk
        exact Or.inr ⟨i, hi.elim (hrhsv i) fun ⟨t, ht, hi⟩ => hensv t ht i hi, rfl⟩
  have hg : ∀ k ∈ ((clauseAxiom c fn cl).sortVars.map KoreAML.sortVarKey ++
      KoreAML.freeOf [] (clauseAxiom c fn cl).pattern).eraseDups, ∀ m,
      (KoreAML.guardOf tbl k).interpret I e' m := by
    intro k hk m'
    rcases List.mem_append.mp (List.mem_eraseDups.mp hk) with hk | hk
    · obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hk
      rw [mem_one h1]
      show (KoreAML.guardOf tbl (.sortVar "R")).interpret I e' m'
      rw [KoreAML.interp_guard_sortVar hD, valOf_ev hRmem]
      exact hσr2
    · rcases hfree k hk with ⟨j, s, hj, rfl⟩ | ⟨i, hi, rfl⟩
      · rw [KoreAML.interp_guard_evar hD, trSort_srt]
        obtain ⟨w, hw, -⟩ : ∃ w, ws[j]? = some w ∧ True := by
          have hjn : j < ws.length := by rw [hlen]; simpa using (List.getElem?_eq_some_iff.mp hj).1
          exact ⟨_, List.getElem?_eq_getElem hjn, trivial⟩
        obtain ⟨a, rfl, hsw⟩ := hargsort j s w hj hw
        rw [hXv j _ w hj hw]
        exact (elemOf_spec hI hsw e').2
      · obtain ⟨w, hw, hsw⟩ := hvsort i hi
        have hk := canonKey_eq c hi
        rw [hk, KoreAML.interp_guard_evar hD, trSort_srt, ← hk, hVv i hi, hw]
        exact (elemOf_spec hI hsw e').2
  have hall' : ∀ a, Inh I σr a →
      ((KoreAML.tr ⟨tbl, []⟩ (symApp c fn.label
        (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName))))).interpret I e' a ↔
        (KoreAML.tr ⟨tbl, []⟩ (clauseRight c fn cl)).interpret I e' a) := fun m0 hm0 => by
    have hP := (KoreAML.trAxiom_at hD hax e' hg m0).mpr (by
      show (KoreAML.inhOf (KoreAML.trSort tbl KoreAML.R)).interpret I e' m0
      rw [KoreAML.interp_inhOf_of hRv]; exact hm0)
    have hP' : (KoreAML.tr ⟨tbl, []⟩ (.implies KoreAML.R (clausePrem c fn cl) (clauseConcl c fn cl))).interpret I e' m0 := hP
    rw [KoreAML.tr, KoreAML.interp_sImp] at hP'
    obtain ⟨-, himp⟩ := hP'
    have hprem := himp (by
      unfold clausePrem premise
      rw [tr_and2, KoreAML.interp_sAnd]
      refine ⟨?_, argsConj_den hI hnn.1 htr hσ' (canonVars_length c cl.vars) hag hRv hσr2 hm0 hmatch fn.args 0
        hplain hpats (fun s hs => hnum s (List.mem_cons_of_mem _ hs)) ?_⟩
      · cases hq : cl.req with
        | none =>
          simp only [Option.map_none, reqPat]
          rw [KoreAML.tr, KoreAML.interp_sTop hD isFree_R, KoreAML.interp_inhOf_of hRv]
          exact hm0
        | some t =>
          simp only [Option.map_some, reqPat]
          rw [KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt]; exact hσB1) hRv hσB2 hσr2]
          refine ⟨hm0, fun a _ => ?_⟩
          rw [ihreq tbl e' hag t hq a, KoreAML.tr_dv]
          unfold den KoreAML.den bool
          rw [GroundTerm.kore, sortName_bool, KoreAML.tr_dv]
          exact Iff.rfl
      · intro k s w hk hw m'
        rw [Nat.zero_add]
        obtain ⟨w', hw', hsw⟩ := sortsOf_get hws hk
        rw [hw] at hw'; cases hw'
        rw [hXv k (c.sortName s) w (by rw [List.getElem?_map, hk]; rfl) hw]
        exact ((elemOf_spec hI hsw e').1 m').symm)
    unfold clauseConcl at hprem
    rw [KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt]; exact hσr1) hRv hσr2 hσr2] at hprem
    obtain ⟨-, hall⟩ := hprem
    exact hall m0 hm0
  have hcall : ∀ m, (KoreAML.den (symApp c fn.label (GroundTerm.koreList c ws))).interpret I e0 m ↔
      (KoreAML.tr ⟨tbl, []⟩ (symApp c fn.label
        (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName))))).interpret I e' m := by
    intro m
    unfold KoreAML.den
    rw [tr_symApp, tr_symApp]
    refine call_congr (e0 := e0) (e' := e') (fn.args.map c.sortName) ws 0 _ _ (by rw [List.length_map]; exact hlen)
      (fun k s w hk hw m => ?_) (fun m => symHead_congr (e := e0) (e' := e') _ m) m
    rw [Nat.zero_add, hXv k s w hk hw]
    obtain ⟨a, -, hsw⟩ := hargsort k s w hk hw
    exact (elemOf_spec hI hsw e0).1 m
  have harity : ∀ a, (KoreAML.tr ⟨tbl, []⟩ (symApp c fn.label
      (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName))))).interpret I e' a → Inh I σr a := by
    intro a ha
    refine (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσr1).mp (symArity_at hI (fn_sig_mem hfnm) e' a ?_)
    rw [tr_symApp] at ha
    have := call_arity (fn.args.map c.sortName) 0 _ (symHead c fn.label) a ha
      (fun k s hk => ?_) (fun _ h => h)
    · exact this
    · rw [Nat.zero_add]
      obtain ⟨w, hw, -⟩ : ∃ w, ws[k]? = some w ∧ True := by
        have hjn : k < ws.length := by rw [hlen]; simpa using (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨_, List.getElem?_eq_getElem hjn, trivial⟩
      obtain ⟨b, rfl, hsw⟩ := hargsort k s w hk hw
      rw [hXv k _ w hk hw]
      exact (elemOf_spec hI hsw e').2
  constructor
  · intro hm
    have h1 := (hcall m).mp hm
    have h2 := (hall' m (harity m h1)).mp h1
    exact (Res_closed r e' e0 m).mp ((ihrhs tbl e' hag m).mp h2)
  · intro hm
    have hm' := (Res_closed r e0 e' m).mp hm
    have hin : Inh I σr m := by
      cases r with
      | none => exact hm.elim
      | some v =>
        have hsv := hr v rfl
        have hs := elemOf_spec hI hsv e'
        rw [(hs.1 m).mp hm']
        exact (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσr1).mp hs.2
    exact (hcall m).mpr ((hall' m hin).mpr ((ihrhs tbl e' hag m).mpr hm'))

end

end KCore.Faithful.PrioTextWitness
