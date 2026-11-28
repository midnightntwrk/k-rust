/-
  The no-direction sentences of rdr-config-deep.kompile.kore, all 273 of the class of its tie
  (`test/TieRdrConfigDeep.lean`, `classes`), in one model of the theory, for every interpretation H
  of the parameters: the equations that define a generated symbol (the cell initializers, the
  counter's getter, the sorts' projections), the counter initializer's `functional` axiom, and the
  `functional` axioms of the hooked map functions `_-Map_` (539), `_<=Map_` (540) and `updateMap`
  (834), which no read sentence applies. From the package root run
  `test/lake-serial.sh KcoreTests.GenEqsNodirRdrConfigDeepTree`, then
  `lake env lean -j1 test/GenEqsNodirRdrConfigDeepAbsent.lean` and
  `lake env lean -j1 test/GenEqsNodirRdrConfigDeep.lean`.

  The text is the construct fixture rdr-config-deep, a configuration of 63 nested cells around
  `<k> $PGM:K </k>`, by K 7.1.337's kompile. Its user module is read as the account reads it
  (`consumedWith`, `Account.lean`): the kernel checks the equation field of the six segments
  used by the model at the context of the whole module. Comparing the entire `Scan` for
  segment 12 exhausts the 12 GiB scope even though the kernel checks that its equation field is empty.
  The model reads the listed
  equations from the scan's blocks that hold exactly the listed equations (`eqsN`, a sublist of
  `S.eqs`: `eqsN_sub`); the names `E` that `envOf` gives (computed, not checked here) are data for
  the checks (`nodSentEqB` reads them), and the instance holds whatever names they read.

  The sentences are named by index (`AxiomDecl.index`, the text's axiom numbers): `eqIdx` the
  equations (as `Parse.scanEqn` reads each), `funIdx` the constants' `functional` axioms
  (`GenEqs.nodFunctional?`), `funAtIdx` and `funValIdx` the hooked map functions' `functional`
  axioms (`GenEqs.nodFunctionalAt?`). They are the no-direction class of the tie (`listed_class`),
  each applies a symbol Γ lacks (`listed_absent` in `GenEqsNodirRdrConfigDeepAbsent.lean`), and
  `sents` are the user module's axioms of these indices (`sents_eq`).

  Nothing here writes a right side, a value or a `G` by hand but the value of `_<=Map_`. The model
  is the arm's (`GenEqs.model_with_inits_arm`): `G` read from the equations along the cell tree
  (`GenEqs.armG`), the getter and the projections by `GenEqs.armBase`. The names are the tree's
  initializers bottom up (`order`, the presentation's: `order_eq`) and the listed equations' other
  symbols, each borne by no symbol of the semantics (`GenEqs.nodLackedB`), so that no premise of the
  theory names it. The text states nothing of the hooked map functions but that they are
  `functional`, and Γ lacks them: the model gives `_-Map_` and `updateMap` their first argument
  (a map) and `_<=Map_` the value `false` (`GenEqs.nod_instance_funv_lacked`). The sorts of each
  right side are read from the text (`GenEqs.nodTy`, `nodR`) and checked (`nodOrderB`), and each
  listed equation is one of the shapes `GenEqs.nod_eqB` takes (`nodSentEqB`): so each holds at every
  list of values of its variables' sorts (`GenEqs.NodEqn`). The checks read no interpretation, so
  they are decided once on the data and the model is had for every H
  (`GenEqs.nod_instance_funv_lacked_withHooks`), with `FnHyp` under every H as the tie has it
  (`fnHypH`).

  The decisions read names by their codes where they compare them with Γ's symbols (`gSymCodes`,
  `KoreAML.Distinct.strCode`), read the names' sorts from a table checked once (`tbl_ok`,
  `GenEqs.nodR_eq_tbl`) rather than reading the tree below each name again, and are cut into blocks.
-/
import KcoreTests.GenEqsNodirRdrConfigDeepTree

set_option autoImplicit false
set_option maxRecDepth 1000000

open KCore KCore.Parse KCore.GenEqs

namespace GenEqsNodirRdrConfigDeep

private def keepSeg (i : Nat) := [39, 40, 50, 51, 52, 53].contains i
private noncomputable def blockEqs (ss : List Kore.Sentence) := (scanWith (scanCtx m.sentences) ss).eqs

/-- **The equations the model reads are among the account's.** -/
theorem eqsN_sub : eqsN.Sublist S.eqs := by
  have sel : (kore.segs.zipIdx.filter (fun p => keepSeg p.2)).map Prod.fst =
      [kore.seg39, kore.seg40, kore.seg50, kore.seg51, kore.seg52, kore.seg53] := by kernel_rfl
  have h := selectedEqs_sublist kore.segs keepSeg
  rw [sel] at h
  change (blockEqs kore.seg39 ++ (blockEqs kore.seg40 ++ (blockEqs kore.seg50 ++
    (blockEqs kore.seg51 ++ (blockEqs kore.seg52 ++ (blockEqs kore.seg53 ++ [])))))).Sublist S.eqs at h
  rw [show blockEqs kore.seg39 = stage.scan39.eqs by kernel_rfl,
    show blockEqs kore.seg40 = stage.scan40.eqs by kernel_rfl,
    show blockEqs kore.seg50 = stage.scan50.eqs by kernel_rfl,
    show blockEqs kore.seg51 = stage.scan51.eqs by kernel_rfl,
    show blockEqs kore.seg52 = stage.scan52.eqs by kernel_rfl,
    show blockEqs kore.seg53 = stage.scan53.eqs by kernel_rfl, List.append_nil] at h
  simpa only [eqsN, eqsInit, eqsProj, List.append_assoc] using h

set_option maxHeartbeats 4000000 in
/-- **Each listed equation is one the lemmas hold of.** -/
theorem eqs_ok : eqIdx.all (nodSentEqB E.N E.src eqsN c cells names order sents) = true := by
  rw [show eqIdx = eqIdxInit ++ eqIdxProj from rfl, List.all_append, Bool.and_eq_true]
  refine ⟨initEqs_ok, ?_⟩
  unfold nodSentEqB nodEqB
  rw [nodR_eq]
  decide_all_blocks 13 15


/-- **Each listed `functional` axiom of a constant is a constant initializer's, of its right side's
sort.** -/
theorem funs_ok : funIdx.all (nodSentFunB c eqsN names order sents) = true := by
  unfold nodSentFunB
  rw [nodR_eq]
  decide +kernel

/-- **The `functional` axioms of `_-Map_` and `updateMap`: their first variable is of their sort.** -/
theorem funAt_ok : funAtIdx.all (nodSentFunAtB c fs sents) = true := by decide +kernel
/-- **The `functional` axiom of `_<=Map_`: `false` is of its sort.** -/
theorem funVal_ok : funValIdx.all (nodSentFunValB c fs fv sents) = true := by decide +kernel


/-- **For every H, one model of `Γc ∪ Γstep` of `c.withHooks H`, whose steps at configurations
are `Step`'s, in which each of the 273 no-direction sentences holds**: each listed equation at every
list of values of its variables' sorts, each listed `functional` axiom of a constant, and the
`functional` axioms of the hooked map functions at every list of values of their variables' sorts;
read as the account reads the text. Unlike the sibling instances it does not state `envOf m S = .ok E`:
the instance holds at any names the checks read (`nod_instance_funv_lacked_withHooks` is parametric in
them), no consumer reads that conjunct, and its decision alone exceeds 12 GiB on this text. -/
theorem nodir_instance (H : HookParams) :
    kore.modules.getLast? = some m ∧ eqsN.Sublist S.eqs ∧ listed = nodirClass ∧
    ∃ I : ML.Interpretation KoreAML.Sym Faithful.Model.Elem,
      (I ⊧ᴵP (Faithful.Γc (cH H) ∪ Faithful.Γstep (cH H))) ∧
      (∀ x y : Config (cH H), Step (cH H) x y ↔ ¬ (I ⊧ᴵ (den (cH H) x.val ⇒ ∼ KoreAML.sNext (den (cH H) y.val)))) ∧
      (∀ i ∈ eqIdx, ∃ ad ∈ U.all, ad.index = i ∧ ∃ e, scanEqn (.axiom ad.ax) = some e ∧ NodEqn (cH H) I e) ∧
      (∀ i ∈ funIdx, ∃ ad ∈ U.all, ad.index = i ∧ ∃ L S, nodFunctional? ad.ax = some (L, S) ∧ NodFun (cH H) I L S) ∧
      (∀ i ∈ funAtIdx ++ funValIdx, ∃ ad ∈ U.all, ad.index = i ∧ ∃ L xs S, nodFunctionalAt? ad.ax = some (L, xs, S) ∧
        NodFunAt (cH H) I L xs S) := by
  obtain ⟨I, h1, h2, h3, h4, h5, h6⟩ := nod_instance_funv_lacked_withHooks c coreOK fnHypH noRaw E.N E.src eqsN cells
    names order sents eqIdx funIdx fs fv funAtIdx funValIdx names_ok rank hord sorts_ok fixed_ok eqs_ok funs_ok fs_ok
    funAt_ok funVal_ok H
  have hU : ∀ ad ∈ sents, ad ∈ U.all := fun ad h => by
    rw [← sents_eq] at h; exact (List.mem_filter.mp h).1
  refine ⟨last_eq, eqsN_sub, listed_class, I, h1, h2, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨ad, ha, rest⟩ := h3 i hi; exact ⟨ad, hU ad ha, rest⟩
  · obtain ⟨ad, ha, rest⟩ := h4 i hi; exact ⟨ad, hU ad ha, rest⟩
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨ad, ha, rest⟩ := h5 i hi; exact ⟨ad, hU ad ha, rest⟩
    · obtain ⟨ad, ha, rest⟩ := h6 i hi; exact ⟨ad, hU ad ha, rest⟩

/-- info: 'GenEqsNodirRdrConfigDeep.nodir_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodir_instance

end GenEqsNodirRdrConfigDeep
