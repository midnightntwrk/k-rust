/-
  The registry family on kore.k's text as kompile wrote it (C14, the surplus of the signature;
  `examples/ref-kk/RefKk/definition.kore`), on the literals `kore` and `defn`. Nothing here reads
  `Parse.parse` or `emit`. Run from the package root: `lake env lean -j1 test/TieKkRegistry.lean`.

  `ss` and `ks` are computed from the text: the registry sorts it does not declare without sort
  parameters, and the interpreted hooked symbols (`hookSigs`) it does not declare without sort
  parameters, the same two tests by which `surplusItem` classes an item of the signature as
  surplus. They are the lists `ssL` (16 sorts) and `ksL` (54 symbols) written out (`ss_eq`,
  `ks_eq`, a kernel decision each); the conjuncts are decided at the written lists, which costs
  the kernel less (`graphsB` on kimp: 6.8 GiB at the written lists, 10.2 GiB at the computed ones).

  - `registry_detached`: `detachedB c ss ks = true`. Each conjunct is its own kernel decision, and
    `detachedB` is reassembled from them. The signature's 384 items are decided by ranges
    (`regAllE_range`), once for `listsB`'s conjunct (`sigCE`) and once for the surplus items
    (`sigSE`). The items of the other lists (the constructors', the functions', the
    rules', the closure item of the step) are decided list by list on `cleanF`, which is `clean`
    computed by recursion on the pattern (`cleanF_eq`): one decision of the four lists together
    exceeds 12 GiB.
    `graphsB` is decided conjunct by conjunct and by blocks of 20 entries (`decide_cheap`).
    By `detached_of_decided` the names of `ss` and `ks` are detached from `c`
    (`registry_names_detached`): every premise of the theory that names one of them is an item of
    the registry family (`RegistryItem`).
  - `surplus_registry`: every item of `sigItems c` that `surplusItem` classes as surplus (those of
    `sig_origin`, test/TieKkSig.lean, that are no declaration's item) names one of those names,
    so it is a `RegistryItem` at them.
  - `kk_conservative`, `kk_exact_own`: the registry family at those names is conservative
    (`registry_conservative`) and no step at values rests on it (`exact_own`), under `FnHyp c`,
    here a hypothesis: kore.k's functions leave obligations of termination and agreement that no
    decision closes (the generated package names them), so `FnHyp c` is not decided on the text.
  - `kk_registry_everyH`: the names detached, the family conservative and no step at values resting on
    it, at `c.withHooks H` for every H, under
    `FnHyp (c.withHooks H)`: `detachedB` reads no interpretation (`detachedB_withHooks`).
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.TieKkRegistry

open KCore ML Faithful KoreAML DetachedB

kore_term kore from "examples/ref-kk/RefKk/definition.kore"
definition_of defn from "examples/ref-kk/RefKk/definition.kore"

noncomputable abbrev c : Semantics := defn.sem

theorem coreOK : c.coreOK = true := by decide_cheap
theorem preTop : c.clausesPreTop = true := by decide +kernel

/-- The registry sorts the text does not declare without sort parameters. -/
noncomputable def ss : List Srt := (List.range nRegSorts).filter fun s =>
  !(kore.sortDecls.any fun sd => sd.name == "Sort" ++ regSortNames.getD s "" && sd.params.isEmpty)

/-- The interpreted hooked symbols the text does not declare without sort parameters. -/
noncomputable def ks : List Sym := (hookSigs.map (·.name)).filter fun k =>
  !(kore.symbolDecls.any fun sd => sd.name == regSymNames.getD k "" && sd.params.isEmpty)

/-- `ss`, written out. -/
-- kk/tie-data.py: BEGIN ssks
def ssL : List Srt := [8, 9, 12, 13, 14, 15, 16, 21, 22, 23, 24, 25, 26, 27, 28, 29]

/-- `ks`, written out. -/
def ksL : List Sym := [233, 234, 230, 231, 232, 228, 236, 238, 239, 240, 252, 255, 256, 257, 258, 259,
  260, 226, 227, 222, 223, 237, 261, 253, 254, 304, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319,
  299, 305, 379, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 369, 370, 371, 368]
-- kk/tie-data.py: END ssks

theorem ss_eq : ss = ssL := by decide +kernel
theorem ks_eq : ks = ksL := by decide +kernel

/-! ## Decisions over a list, by ranges -/

/-- `p` holds from `a` on where it holds on the `n` members from `a` and from `a + n` on. -/
theorem regAllE_range {α : Type} {l : List α} {p : α → Bool} {a n : Nat}
    (h : ((l.drop a).take n).all p = true) (ht : (l.drop (a + n)).all p = true) :
    (l.drop a).all p = true := by
  rw [← List.take_append_drop n (l.drop a), List.all_append, h, List.drop_drop, ht]; rfl

/-! ## `clean`, by recursion on the pattern -/

/-- `clean`, by recursion on the pattern, with no list of its symbols built. -/
def cleanF (c : Semantics) (ss : List Srt) (ks : List Sym) : KoreAML.P → Bool
  | .symbol σ => !isName c ss ks σ
  | .application a b | .implication a b => cleanF c ss ks a && cleanF c ss ks b
  | .existential _ a | .mu _ a => cleanF c ss ks a
  | _ => true

theorem cleanF_eq (c : Semantics) (ss : List Srt) (ks : List Sym) :
    ∀ φ : KoreAML.P, cleanF c ss ks φ = clean c ss ks φ
  | .symbol σ => by simp [cleanF]
  | .application a b => by rw [cleanF, cleanF_eq c ss ks a, cleanF_eq c ss ks b]; exact (clean_app a b).symm
  | .implication a b => by rw [cleanF, cleanF_eq c ss ks a, cleanF_eq c ss ks b]; exact (clean_imp a b).symm
  | .existential x a => by rw [cleanF, cleanF_eq c ss ks a]; exact (clean_ex x a).symm
  | .mu X a => by rw [cleanF, cleanF_eq c ss ks a]; exact (clean_mu X a).symm
  | .evar _ => rfl
  | .svar _ => rfl
  | .bottom => rfl

/-! ## `detachedB` at the written lists, conjunct by conjunct -/

theorem sortsE : sortsB c ssL ksL = true := by decide +kernel
theorem hooksE : ksL.all (fun k => hookSigs.any (·.name == k)) = true := by decide +kernel
theorem collsE : builtinColls.all (fun k => sOK c ssL ksL k.sort || (collAxioms c k).isEmpty) = true := by
  decide +kernel
theorem valuesE : valuesB c ssL ksL = true := by decide +kernel
theorem graphsE : graphsB c ssL ksL = true := by unfold graphsB; decide_cheap 20
theorem allCollsE : c.allColls.all (fun k =>
    if builtinColls.contains k && ssL.contains k.sort then (collAxioms c k).isEmpty
    else clean c ssL ksL (collNoJunk c k) && (collAxioms c k).all (clean c ssL ksL)) = true := by decide +kernel
theorem boolE : clean c ssL ksL (boolClosed c) = true := by decide +kernel

theorem consE : (consItemsK c).all (fun it => cleanF c ssL ksL it.pat) = true := by decide +kernel
set_option maxHeartbeats 0 in
/-- The functions' items, function by function, by blocks of 8 functions: one decision of them all
exceeds 12 GiB. -/
theorem fnE : c.allFns.all (fun f =>
    (kernelItems (fnEquationsK c f)).all (fun it => cleanF c ssL ksL it.pat)) = true := by decide_cheap 8
theorem ruleE : (ruleItems c).all (fun it => cleanF c ssL ksL it.pat) = true := by decide +kernel
theorem closureE : cleanF c ssL ksL (stepClosureItem c).pat = true := by decide +kernel

theorem itemsE : (consItemsK c ++ fnItems c ++ ruleItems c ++ [stepClosureItem c]).all
    (fun it => clean c ssL ksL it.pat) = true := by
  rw [List.all_eq_true]
  intro it hit
  rw [← cleanF_eq]
  simp only [List.mem_append, List.mem_singleton] at hit
  rcases hit with ((h | h) | h) | h
  · exact List.all_eq_true.mp consE it h
  · obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp h
    exact List.all_eq_true.mp (List.all_eq_true.mp fnE f hf) it hit
  · exact List.all_eq_true.mp ruleE it h
  · rw [h]; exact closureE

/-- An item of the signature names none of the names or is the registry's own (`listsB`). -/
noncomputable def sigC (it : Item) : Bool := clean c ssL ksL it.pat || regSig c ssL ksL it.pat

/-- An item of the signature that `surplusItem` classes as surplus names one of the names. The
names are looked for first: where one is found, `surplusItem`'s search of the text is not made. -/
noncomputable def sigS (it : Item) : Bool := (psyms it.pat).any (isName c ssL ksL) || !surplusItem kore it

-- kk/tie-data.py: BEGIN sigCE
theorem sigCE_0 : (((sigItems c).drop 0).take 18).all sigC = true := by decide +kernel
theorem sigCE_18 : (((sigItems c).drop 18).take 16).all sigC = true := by decide +kernel
theorem sigCE_34 : (((sigItems c).drop 34).take 25).all sigC = true := by decide +kernel
theorem sigCE_59 : (((sigItems c).drop 59).take 25).all sigC = true := by decide +kernel
theorem sigCE_84 : (((sigItems c).drop 84).take 25).all sigC = true := by decide +kernel
theorem sigCE_109 : (((sigItems c).drop 109).take 25).all sigC = true := by decide +kernel
theorem sigCE_134 : (((sigItems c).drop 134).take 25).all sigC = true := by decide +kernel
theorem sigCE_159 : (((sigItems c).drop 159).take 25).all sigC = true := by decide +kernel
theorem sigCE_184 : (((sigItems c).drop 184).take 25).all sigC = true := by decide +kernel
theorem sigCE_209 : (((sigItems c).drop 209).take 25).all sigC = true := by decide +kernel
theorem sigCE_234 : (((sigItems c).drop 234).take 25).all sigC = true := by decide +kernel
theorem sigCE_259 : (((sigItems c).drop 259).take 25).all sigC = true := by decide +kernel
theorem sigCE_284 : (((sigItems c).drop 284).take 22).all sigC = true := by decide +kernel
theorem sigCE_306 : (((sigItems c).drop 306).take 12).all sigC = true := by decide +kernel
theorem sigCE_318 : (((sigItems c).drop 318).take 15).all sigC = true := by decide +kernel
theorem sigCE_333 : (((sigItems c).drop 333).take 22).all sigC = true := by decide +kernel
theorem sigCE_355 : (((sigItems c).drop 355).take 12).all sigC = true := by decide +kernel
theorem sigCE_367 : (((sigItems c).drop 367).take 12).all sigC = true := by decide +kernel
theorem sigCE_379 : ((sigItems c).drop 379).all sigC = true := by decide +kernel

theorem sigCE : (sigItems c).all sigC = true :=
    regAllE_range (a := 0) (n := 18) sigCE_0 <|
    regAllE_range (a := 18) (n := 16) sigCE_18 <|
    regAllE_range (a := 34) (n := 25) sigCE_34 <|
    regAllE_range (a := 59) (n := 25) sigCE_59 <|
    regAllE_range (a := 84) (n := 25) sigCE_84 <|
    regAllE_range (a := 109) (n := 25) sigCE_109 <|
    regAllE_range (a := 134) (n := 25) sigCE_134 <|
    regAllE_range (a := 159) (n := 25) sigCE_159 <|
    regAllE_range (a := 184) (n := 25) sigCE_184 <|
    regAllE_range (a := 209) (n := 25) sigCE_209 <|
    regAllE_range (a := 234) (n := 25) sigCE_234 <|
    regAllE_range (a := 259) (n := 25) sigCE_259 <|
    regAllE_range (a := 284) (n := 22) sigCE_284 <|
    regAllE_range (a := 306) (n := 12) sigCE_306 <|
    regAllE_range (a := 318) (n := 15) sigCE_318 <|
    regAllE_range (a := 333) (n := 22) sigCE_333 <|
    regAllE_range (a := 355) (n := 12) sigCE_355 <|
    regAllE_range (a := 367) (n := 12) sigCE_367 <|
    sigCE_379
-- kk/tie-data.py: END sigCE

-- kk/tie-data.py: BEGIN sigSE
theorem sigSE_0 : (((sigItems c).drop 0).take 9).all sigS = true := by decide +kernel
theorem sigSE_9 : (((sigItems c).drop 9).take 9).all sigS = true := by decide +kernel
theorem sigSE_18 : (((sigItems c).drop 18).take 16).all sigS = true := by decide +kernel
theorem sigSE_34 : (((sigItems c).drop 34).take 13).all sigS = true := by decide +kernel
theorem sigSE_47 : (((sigItems c).drop 47).take 12).all sigS = true := by decide +kernel
theorem sigSE_59 : (((sigItems c).drop 59).take 13).all sigS = true := by decide +kernel
theorem sigSE_72 : (((sigItems c).drop 72).take 12).all sigS = true := by decide +kernel
theorem sigSE_84 : (((sigItems c).drop 84).take 13).all sigS = true := by decide +kernel
theorem sigSE_97 : (((sigItems c).drop 97).take 12).all sigS = true := by decide +kernel
theorem sigSE_109 : (((sigItems c).drop 109).take 13).all sigS = true := by decide +kernel
theorem sigSE_122 : (((sigItems c).drop 122).take 12).all sigS = true := by decide +kernel
theorem sigSE_134 : (((sigItems c).drop 134).take 13).all sigS = true := by decide +kernel
theorem sigSE_147 : (((sigItems c).drop 147).take 12).all sigS = true := by decide +kernel
theorem sigSE_159 : (((sigItems c).drop 159).take 13).all sigS = true := by decide +kernel
theorem sigSE_172 : (((sigItems c).drop 172).take 12).all sigS = true := by decide +kernel
theorem sigSE_184 : (((sigItems c).drop 184).take 13).all sigS = true := by decide +kernel
theorem sigSE_197 : (((sigItems c).drop 197).take 12).all sigS = true := by decide +kernel
theorem sigSE_209 : (((sigItems c).drop 209).take 13).all sigS = true := by decide +kernel
theorem sigSE_222 : (((sigItems c).drop 222).take 12).all sigS = true := by decide +kernel
theorem sigSE_234 : (((sigItems c).drop 234).take 13).all sigS = true := by decide +kernel
theorem sigSE_247 : (((sigItems c).drop 247).take 12).all sigS = true := by decide +kernel
theorem sigSE_259 : (((sigItems c).drop 259).take 13).all sigS = true := by decide +kernel
theorem sigSE_272 : (((sigItems c).drop 272).take 12).all sigS = true := by decide +kernel
theorem sigSE_284 : (((sigItems c).drop 284).take 11).all sigS = true := by decide +kernel
theorem sigSE_295 : (((sigItems c).drop 295).take 11).all sigS = true := by decide +kernel
theorem sigSE_306 : (((sigItems c).drop 306).take 12).all sigS = true := by decide +kernel
theorem sigSE_318 : (((sigItems c).drop 318).take 15).all sigS = true := by decide +kernel
theorem sigSE_333 : (((sigItems c).drop 333).take 11).all sigS = true := by decide +kernel
theorem sigSE_344 : (((sigItems c).drop 344).take 11).all sigS = true := by decide +kernel
theorem sigSE_355 : (((sigItems c).drop 355).take 12).all sigS = true := by decide +kernel
theorem sigSE_367 : (((sigItems c).drop 367).take 12).all sigS = true := by decide +kernel
theorem sigSE_379 : ((sigItems c).drop 379).all sigS = true := by decide +kernel

theorem sigSE : (sigItems c).all sigS = true :=
    regAllE_range (a := 0) (n := 9) sigSE_0 <|
    regAllE_range (a := 9) (n := 9) sigSE_9 <|
    regAllE_range (a := 18) (n := 16) sigSE_18 <|
    regAllE_range (a := 34) (n := 13) sigSE_34 <|
    regAllE_range (a := 47) (n := 12) sigSE_47 <|
    regAllE_range (a := 59) (n := 13) sigSE_59 <|
    regAllE_range (a := 72) (n := 12) sigSE_72 <|
    regAllE_range (a := 84) (n := 13) sigSE_84 <|
    regAllE_range (a := 97) (n := 12) sigSE_97 <|
    regAllE_range (a := 109) (n := 13) sigSE_109 <|
    regAllE_range (a := 122) (n := 12) sigSE_122 <|
    regAllE_range (a := 134) (n := 13) sigSE_134 <|
    regAllE_range (a := 147) (n := 12) sigSE_147 <|
    regAllE_range (a := 159) (n := 13) sigSE_159 <|
    regAllE_range (a := 172) (n := 12) sigSE_172 <|
    regAllE_range (a := 184) (n := 13) sigSE_184 <|
    regAllE_range (a := 197) (n := 12) sigSE_197 <|
    regAllE_range (a := 209) (n := 13) sigSE_209 <|
    regAllE_range (a := 222) (n := 12) sigSE_222 <|
    regAllE_range (a := 234) (n := 13) sigSE_234 <|
    regAllE_range (a := 247) (n := 12) sigSE_247 <|
    regAllE_range (a := 259) (n := 13) sigSE_259 <|
    regAllE_range (a := 272) (n := 12) sigSE_272 <|
    regAllE_range (a := 284) (n := 11) sigSE_284 <|
    regAllE_range (a := 295) (n := 11) sigSE_295 <|
    regAllE_range (a := 306) (n := 12) sigSE_306 <|
    regAllE_range (a := 318) (n := 15) sigSE_318 <|
    regAllE_range (a := 333) (n := 11) sigSE_333 <|
    regAllE_range (a := 344) (n := 11) sigSE_344 <|
    regAllE_range (a := 355) (n := 12) sigSE_355 <|
    regAllE_range (a := 367) (n := 12) sigSE_367 <|
    sigSE_379
-- kk/tie-data.py: END sigSE

/-! ## The registry family -/

theorem registry_detachedL : detachedB c ssL ksL = true := by
  simp only [detachedB, listsB, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨sortsE, hooksE⟩, collsE⟩, ⟨⟨⟨sigCE, itemsE⟩, allCollsE⟩, boolE⟩⟩, valuesE⟩, graphsE⟩

/-- **`detachedB` holds on kk** at the registry sorts and interpreted hooked symbols the text does
not declare. -/
theorem registry_detached : detachedB c ss ks = true := by
  rw [ss_eq, ks_eq]; exact registry_detachedL

/-- The names of `ss` and `ks` are detached from `c`. -/
theorem registry_names_detached : Detached c (DetachedB.names c ss ks) :=
  detached_of_decided c ss ks coreOK registry_detached

/-- **Every surplus item of the signature is a `RegistryItem`** at the names of `ss` and `ks`: it
is a premise of the theory (an item of `sigItems c`) naming one of them. -/
theorem surplus_registry : ∀ it ∈ sigItems c, surplusItem kore it = true →
    RegistryItem c (DetachedB.names c ss ks) it.pat := by
  intro it hit hsur
  have h2 : sigS it = true := List.all_eq_true.mp sigSE it hit
  rw [sigS, hsur, Bool.not_true, Bool.or_false, ← ss_eq, ← ks_eq] at h2
  obtain ⟨σ, hσ, hn⟩ := List.any_eq_true.mp h2
  have hΓ : (Γc c ∪ Γstep c) it.pat :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨it, hit, rfl⟩)))))))))
  exact registry_names_detached.2.2 it.pat hΓ ⟨σ, hσ, isName_iff.mp hn⟩

/-! ## The registry family is conservative on kore.k -/

/-- **The registry family at the names kore.k does not declare is conservative**, under `FnHyp c`. -/
theorem kk_conservative (hf : FnHyp c) : RegistryConservative c (DetachedB.names c ss ks) :=
  registry_conservative c ss ks coreOK (fnModel_of_fnHyp coreOK hf).1 registry_detached

/-- **No step of kore.k at values rests on the registry family** at the names it does not declare,
under `FnHyp c`. -/
theorem kk_exact_own (hf : FnHyp c) : ExactOwn c (DetachedB.names c ss ks) :=
  exact_own (hpreTop := preTop) c ss ks coreOK hf registry_detached

/-! ## For every H -/

/-- **The registry family at the names kore.k does not declare, for every H**: detached,
conservative and resting no step at values, at `c.withHooks H`, from the decision at `c`
(`registry_withHooks_of_decided`, `detachedB_withHooks`), under `FnHyp (c.withHooks H)`, a
hypothesis as `kk_conservative`'s is. -/
theorem kk_registry_everyH (H : HookParams) (hf : FnHyp (c.withHooks H)) :
    Detached (c.withHooks H) (DetachedB.names (c.withHooks H) ss ks) ∧
    RegistryConservative (c.withHooks H) (DetachedB.names (c.withHooks H) ss ks) ∧
    ExactOwn (c.withHooks H) (DetachedB.names (c.withHooks H) ss ks) :=
  registry_withHooks_of_decided c H ss ks coreOK preTop hf registry_detached

end KCore.TieKkRegistry

#check @KCore.TieKkRegistry.registry_detached
#check @KCore.TieKkRegistry.registry_names_detached
#check @KCore.TieKkRegistry.surplus_registry
#check @KCore.TieKkRegistry.kk_conservative
#check @KCore.TieKkRegistry.kk_exact_own
#check @KCore.TieKkRegistry.kk_registry_everyH

/-- info: 'KCore.TieKkRegistry.registry_detached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkRegistry.registry_detached
/-- info: 'KCore.TieKkRegistry.surplus_registry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkRegistry.surplus_registry
/-- info: 'KCore.TieKkRegistry.kk_exact_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkRegistry.kk_exact_own
/-- info: 'KCore.TieKkRegistry.kk_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkRegistry.kk_conservative
/-- info: 'KCore.TieKkRegistry.kk_registry_everyH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkRegistry.kk_registry_everyH
