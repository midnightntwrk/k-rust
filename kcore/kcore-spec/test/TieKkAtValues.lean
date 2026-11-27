/-
  Row KORE in K, the classes function functional, hooked functional, collection law and library on
  kore.k's text as kompile wrote it (`examples/ref-kk/RefKk/definition.kore`, user module `KORE`),
  entailed at values, for every interpretation H or for every H meeting `Semantics.libAdmitted`.
  The semantics is the generated package's `RefKk.defn.sem`, and its `coreOK`, which the library's
  statements take, is the package's `RefKk.coreOK_defn`. Each sentence is tied by the library's one
  statement of it (KcoreSpec/LibEv*.lean): the text's axiom is compared with the statement's
  pattern over the registry's names, and its translation with the text's declarations with the
  translation the statement is about. The class lists are those of test/TieKk.lean `classes`.
  Run from the package root with the package built (test/kk-tie-atvalues.sh does both):
  `LEAN_PATH=.lake/pins/kk-tie/.lake/build/lib/lean:$(lake env printenv LEAN_PATH) lean test/TieKkAtValues.lean`.

  - Function functional (`fnFun_at_values`, `fnFun_indices`): the class's 34 sentences, the
    `functional` sentences of the sort predicates `isX`, hold at values in every model of `Γc` for
    every H, from the sort predicates' own results and without `FnHyp`
    (`LibEv.sortPredFun_evC_withHooks`: `coreOK`, the clauses' predicates `\top`, no `\exists` in a
    clause, and no condition over a variable the patterns leave open, `fnFun_clauses`).
  - Hooked functional (`fun_entailed`, `funS_entailed`, `fun_indices`): the class's 61 sentences
    `\exists{R}(Val:s, \equals{s, R}(Val:s, f(K0:s0, …)))` whose symbol is an interpreted hooked
    symbol (`LibEv.functional_ev`). 59 are of symbols that are not partial, for every H; 2, of
    `countAllOccurrences` (210) and `replaceAll` (349), which `hook` leaves
    without a value at points where the library's text declares them `total` (`totalSilentKeys`),
    for every H meeting `silentTotal`, the first conjunct of `libAdmitted` (`funS_entailed`;
    `funS_lib` at `HookParams.lib`).
  - Collection law (`laws_entailed`, `law_indices`): associativity and the two units of `_List_`,
    `_Map_`, `_Set_` (LibEvLaw.lean), the nine sentences of the class.
  - Library (`lib_entailed`, `libSet_entailed`, `libA_entailed`, `lib_indices`): 99 of the
    class's 101. The sixteen predicate equations of `==Int`, `=/=Int`, `==K`, `=/=K`
    (`pred_entailed`); 73 term and function equations, each by its own theorem (`evN`), those of
    STRING-COMMON among them (domains.md 1787 to 1925: `Bool2String`, `String2Bool`, the String
    comparisons, `findChar` and `rfindChar` at the empty set of characters, `countAllOccurrences`
    where the needle does not occur, `replaceFirst`, `replace`, `S1 ==K S2`); the eight Bool
    predicate sentences over set variables (422 to 425, 430, 431, 436, 437), entailed at set
    values (`EntailsAtSetValues`); and 857 (`replaceAll`, 1917) and 864 (`rfindChar`, 1893), for
    every H meeting `libAdmitted` (`libA_entailed`; `ev857_lib`, `ev864_lib` at `HookParams.lib`).
    Sentence 855 holds on the restricted substitutions of ev855. Sentence 554 (`countAllOccurrences`' second equation, 1898), is refuted with the class's 210
    for every H (test/TieKkCountEmpty.lean `s554_210_refuted`).
-/
import RefKk.CoreOK

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.TieKkAtValues

open KCore ML Faithful KoreAML

kore_term kore from "examples/ref-kk/RefKk/definition.kore"
user_axioms U from "examples/ref-kk/RefKk/definition.kore" module "KORE"

noncomputable abbrev c : Semantics := RefKk.defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

/-- `tr s`: the item `Theory.ofDefinition kore` holds for the sentence. -/
noncomputable def trS (ad : AxiomDecl) : Item := trAxiom kore.symbolDecls kore.aliasNames ad

theorem coreOKH (H : HookParams) : (cH H).coreOK = true :=
  (Semantics.coreOK_withHooks c H).trans RefKk.coreOK_defn
theorem shapesOKH (H : HookParams) : (cH H).shapesOK = true := (by decide +kernel : c.shapesOK = true)
theorem boolBelowH (H : HookParams) : Srt.bool ∈ (cH H).sortsBelowKItem :=
  List.contains_iff_mem.mp (by decide +kernel : c.sortsBelowKItem.contains Srt.bool = true)
theorem intBelowH (H : HookParams) : Srt.int ∈ (cH H).sortsBelowKItem :=
  List.contains_iff_mem.mp (by decide +kernel : c.sortsBelowKItem.contains Srt.int = true)
theorem stringBelowH (H : HookParams) : Srt.string ∈ (cH H).sortsBelowKItem :=
  List.contains_iff_mem.mp (by decide +kernel : c.sortsBelowKItem.contains Srt.string = true)

/-! ## Function functional (34): the sort predicates' `functional` sentences, at values in every model of Γc -/

/-- The sentences' indices. -/
-- kk/tie-data.py: BEGIN fnFunIdx
def fnFunIdx : List Nat :=
  [267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286,
   287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300]
-- kk/tie-data.py: END fnFunIdx

/-- The sentences, in text order. -/
noncomputable def fnFunText : List AxiomDecl := U.all.filter fun ad => fnFunIdx.contains ad.index

-- kk/tie-data.py: BEGIN fnFunIndices
theorem fnFun_indices : fnFunText.map (·.index) =
    [267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286,
     287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300] := by
  decide +kernel
-- kk/tie-data.py: END fnFunIndices

/-- The sentence is the `functional` sentence of a sort predicate of `c`, over the one sort
variable `R`, with its variables' sorts the registry's. -/
noncomputable def fnFunOK (ad : AxiomDecl) : Bool :=
  decide (ad.ax.sortVars = [Rv]) &&
    c.sortPreds.any fun fn => decide (ad.ax.pattern = LibEv.funPat c fn.sig) && LibEv.predFunReg c fn.sig

theorem fnFun_checked : fnFunText.all fnFunOK = true := by decide +kernel

/-- None of the 34 reads a declaration or an alias. -/
theorem fnFun_trS : fnFunText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by
  decide +kernel

/-- The clauses' predicates are `\top`, no clause binds a variable by `\exists`, and no clause has
a condition over a variable its patterns leave open. -/
theorem fnFun_clauses : c.clausesPreTop = true ∧
    (c.fns.all fun f => f.clauses.all fun cl => cl.exs.isEmpty) = true ∧
    (c.fns.all fun f => f.clauses.all fun cl => !cl.reqOpen) = true := by
  decide +kernel

theorem fnFun_noWitH (H : HookParams) : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness (cH H) = false := by
  intro fn hfn cl hcl
  have h := List.all_eq_true.mp (List.all_eq_true.mp fnFun_clauses.2.2 fn hfn) cl hcl
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
  simp [Clause.needsWitness, h]

/-- **The function functional sentences hold at values in every model of `Γc`, for every H**
(`EntailsAtValuesΓc`), without `FnHyp`. -/
theorem fnFun_at_values (H : HookParams) : ∀ ad ∈ fnFunText, EntailsAtValuesΓc (cH H) ad (trS ad).pat := by
  intro ad had
  rw [of_decide_eq_true (List.all_eq_true.mp fnFun_trS ad had)]
  have hok := List.all_eq_true.mp fnFun_checked ad had
  simp only [fnFunOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hsv, hany⟩ := hok
  obtain ⟨fn, hfn, hfp⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp
  exact LibEv.sortPredFun_evC_withHooks H RefKk.coreOK_defn fnFun_clauses.1
    (Semantics.fnsNoExs_of_all fnFun_clauses.2.1)
    (fun fn hfn cl hcl hw => absurd hw (by rw [fnFun_noWitH H fn hfn cl hcl]; decide)) hfn hfp.2 ad hfp.1 hsv

/-! ## Hooked functional (61) -/

/-- The indices of the 59 sentences of symbols that are not partial. -/
-- kk/tie-data.py: BEGIN funIdx
def funIdx : List Nat :=
  [45, 46, 51, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91,
   92, 93, 94, 95, 96, 97, 98, 102, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122, 123, 246,
   266, 307, 312, 320, 321, 332, 342, 348, 350, 358, 359, 360, 369]
-- kk/tie-data.py: END funIdx

/-- The sentences, in text order. -/
noncomputable def funText : List AxiomDecl := U.all.filter fun ad => funIdx.contains ad.index

-- kk/tie-data.py: BEGIN funIndices
theorem fun_indices : funText.map (·.index) =
    [45, 46, 51, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91,
     92, 93, 94, 95, 96, 97, 98, 102, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122, 123, 246,
     266, 307, 312, 320, 321, 332, 342, 348, 350, 358, 359, 360, 369] := by
  decide +kernel
-- kk/tie-data.py: END funIndices

/-- The indices of the 2 sentences of symbols of `totalSilentKeys`. -/
-- kk/tie-data.py: BEGIN funSIdx
def funSIdx : List Nat := [210, 349]
-- kk/tie-data.py: END funSIdx

noncomputable def funSText : List AxiomDecl := U.all.filter fun ad => funSIdx.contains ad.index

-- kk/tie-data.py: BEGIN funSIndices
theorem funS_indices : funSText.map (·.index) = [210, 349] := by decide +kernel
-- kk/tie-data.py: END funSIndices

/-- The name of the symbol a sentence of the form `\exists{R}(Val, \equals{s, R}(Val, f(…)))`
applies. -/
def headOf : Kore.Pattern → Option String
  | .exist _ _ (.equals _ _ _ (.app h _ _)) => some h.ident.name
  | _ => none

/-- The signature of the interpreted symbol with the name of the sentence's symbol. -/
def sigOf (ad : AxiomDecl) : Option KCore.CtorSig :=
  (headOf ad.ax.pattern).bind fun n => hookSigs.find? fun k => regSymNames.getD k.name "" == n

/-- The sentence is the `functional` sentence of a symbol of `hookSigs` that is not partial, over
the one sort variable `R`. -/
noncomputable def funOK (ad : AxiomDecl) : Bool :=
  match sigOf ad with
  | some k => decide (ad.ax.pattern = LibEv.funPatR c.registryNames k) && decide (ad.ax.sortVars = [Rv]) && LibEv.funReg c.registryNames k &&
      !partialHooks.contains k.name
  | none => false

/-- The sentence is the `functional` sentence of a symbol of `hookSigs` in `totalSilentKeys`, over
the one sort variable `R`. -/
noncomputable def funSOK (ad : AxiomDecl) : Bool :=
  match sigOf ad with
  | some k => decide (ad.ax.pattern = LibEv.funPatR c.registryNames k) && decide (ad.ax.sortVars = [Rv]) && LibEv.funReg c.registryNames k &&
      totalSilentKeys.contains k.name
  | none => false

theorem fun_checked : funText.all funOK = true := by decide +kernel
theorem funS_checked : funSText.all funSOK = true := by decide +kernel

/-- None of the 61 reads a declaration or an alias. -/
theorem fun_trS : (funText ++ funSText).all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by
  decide +kernel

/-- **Ev for the `functional` sentences of the interpreted symbols that are not partial**: each of
the 59 holds in every model of Γ at every valuation sending its variables to values, for every H. -/
theorem fun_entailed (H : HookParams) : ∀ ad ∈ funText, EntailsAtValues (cH H) ad (trS ad).pat := by
  intro ad had
  rw [of_decide_eq_true (List.all_eq_true.mp fun_trS ad (List.mem_append_left _ had))]
  have hok := List.all_eq_true.mp fun_checked ad had
  unfold funOK at hok
  cases hsig : sigOf ad with
  | none => rw [hsig] at hok; cases hok
  | some k =>
    rw [hsig] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨hp, hsv⟩, hreg⟩, hpar⟩ := hok
    obtain ⟨n, -, hfind⟩ := Option.bind_eq_some_iff.mp hsig
    exact LibEv.functional_ev (coreOKH H) (shapesOKH H) (List.mem_of_find?_eq_some hfind) (Or.inl hpar) hreg ad hp
      hsv

/-- **Ev for the `functional` sentences of `countAllOccurrences` and `replaceAll`**, for every H under which `silentTotal` holds. -/
theorem funS_entailed (H : HookParams) (ht : (cH H).silentTotal) :
    ∀ ad ∈ funSText, EntailsAtValues (cH H) ad (trS ad).pat := by
  intro ad had
  rw [of_decide_eq_true (List.all_eq_true.mp fun_trS ad (List.mem_append_right _ had))]
  have hok := List.all_eq_true.mp funS_checked ad had
  unfold funSOK at hok
  cases hsig : sigOf ad with
  | none => rw [hsig] at hok; cases hok
  | some k =>
    rw [hsig] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hp, hsv⟩, hreg⟩, hts⟩ := hok
    obtain ⟨n, -, hfind⟩ := Option.bind_eq_some_iff.mp hsig
    exact LibEv.functional_ev (coreOKH H) (shapesOKH H) (List.mem_of_find?_eq_some hfind)
      (Or.inr (Or.inl ⟨List.contains_iff_mem.mp hts, ht⟩)) hreg ad hp hsv

theorem funS_lib : ∀ ad ∈ funSText, EntailsAtValues (cH HookParams.lib) ad (trS ad).pat :=
  funS_entailed HookParams.lib (libAdmitted_lib_of_coreOK RefKk.coreOK_defn).1

/-! ## Collection laws (9) -/

theorem law99 (H : HookParams) : EntailsAtValues (cH H) U.ax99 (trS U.ax99).pat := by
  rw [(by decide +kernel : (trS U.ax99).pat = (trAxiom [] [] U.ax99).pat)]
  exact LibEv.listAssoc_ev (coreOKH H) (shapesOKH H) U.ax99 (by decide +kernel) (by decide_text_names)

theorem law100 (H : HookParams) : EntailsAtValues (cH H) U.ax100 (trS U.ax100).pat := by
  rw [(by decide +kernel : (trS U.ax100).pat = (trAxiom [] [] U.ax100).pat)]
  exact LibEv.listUnitR_ev (coreOKH H) (shapesOKH H) U.ax100 (by decide +kernel) (by decide_text_names)

theorem law101 (H : HookParams) : EntailsAtValues (cH H) U.ax101 (trS U.ax101).pat := by
  rw [(by decide +kernel : (trS U.ax101).pat = (trAxiom [] [] U.ax101).pat)]
  exact LibEv.listUnitL_ev (coreOKH H) (shapesOKH H) U.ax101 (by decide +kernel) (by decide_text_names)

theorem law103 (H : HookParams) : EntailsAtValues (cH H) U.ax103 (trS U.ax103).pat := by
  rw [(by decide +kernel : (trS U.ax103).pat = (trAxiom [] [] U.ax103).pat)]
  exact LibEv.mapAssoc_ev (coreOKH H) (shapesOKH H) U.ax103 (by decide +kernel) (by decide_text_names)

theorem law104 (H : HookParams) : EntailsAtValues (cH H) U.ax104 (trS U.ax104).pat := by
  rw [(by decide +kernel : (trS U.ax104).pat = (trAxiom [] [] U.ax104).pat)]
  exact LibEv.mapUnitR_ev (coreOKH H) (shapesOKH H) U.ax104 (by decide +kernel) (by decide_text_names)

theorem law105 (H : HookParams) : EntailsAtValues (cH H) U.ax105 (trS U.ax105).pat := by
  rw [(by decide +kernel : (trS U.ax105).pat = (trAxiom [] [] U.ax105).pat)]
  exact LibEv.mapUnitL_ev (coreOKH H) (shapesOKH H) U.ax105 (by decide +kernel) (by decide_text_names)

theorem law106 (H : HookParams) : EntailsAtValues (cH H) U.ax106 (trS U.ax106).pat := by
  rw [(by decide +kernel : (trS U.ax106).pat = (trAxiom [] [] U.ax106).pat)]
  exact LibEv.setAssoc_ev (coreOKH H) (shapesOKH H) U.ax106 (by decide +kernel) (by decide_text_names)

theorem law108 (H : HookParams) : EntailsAtValues (cH H) U.ax108 (trS U.ax108).pat := by
  rw [(by decide +kernel : (trS U.ax108).pat = (trAxiom [] [] U.ax108).pat)]
  exact LibEv.setUnitR_ev (coreOKH H) (shapesOKH H) U.ax108 (by decide +kernel) (by decide_text_names)

theorem law109 (H : HookParams) : EntailsAtValues (cH H) U.ax109 (trS U.ax109).pat := by
  rw [(by decide +kernel : (trS U.ax109).pat = (trAxiom [] [] U.ax109).pat)]
  exact LibEv.setUnitL_ev (coreOKH H) (shapesOKH H) U.ax109 (by decide +kernel) (by decide_text_names)

/-- The nine collection laws of the text. -/
noncomputable def lawText : List AxiomDecl :=
  [U.ax99, U.ax100, U.ax101, U.ax103, U.ax104, U.ax105, U.ax106, U.ax108, U.ax109]

theorem law_indices : lawText.map (·.index) = [99, 100, 101, 103, 104, 105, 106, 108, 109] := by decide +kernel

/-- **Ev for the collection laws**, for every H. -/
theorem laws_entailed (H : HookParams) : ∀ ad ∈ lawText, EntailsAtValues (cH H) ad (trS ad).pat :=
  List.forall_mem_cons.mpr ⟨law99 H, List.forall_mem_cons.mpr ⟨law100 H, List.forall_mem_cons.mpr ⟨law101 H, List.forall_mem_cons.mpr ⟨law103 H, List.forall_mem_cons.mpr ⟨law104 H, List.forall_mem_cons.mpr ⟨law105 H, List.forall_mem_cons.mpr ⟨law106 H, List.forall_mem_cons.mpr ⟨law108 H, List.forall_mem_cons.mpr ⟨law109 H, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-! ## Library: the predicate equations of the equality symbols (16) -/

/-- The indices of the sentences. -/
def predIdx : List Nat := [414, 415, 416, 417, 418, 419, 420, 421, 426, 427, 428, 429, 432, 433, 434, 435]

/-- The sentences, in text order. -/
noncomputable def predText : List AxiomDecl := U.all.filter fun ad => predIdx.contains ad.index

theorem pred_indices : predText.map (·.index) = [414, 415, 416, 417, 418, 419, 420, 421, 426, 427, 428, 429, 432, 433, 434, 435] := by decide +kernel

/-- The choices of symbol (equality or difference), literal and side of the literal. -/
def choices : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The eight equations of `==Int` and `=/=Int`. -/
def intCands : List LibEv.PredEqn :=
  choices.map fun x => LibEv.eqPred Srt.int (if x.1 then intNe else intEq) x.1 x.2.1 x.2.2

/-- The eight equations of `==K` and `=/=K`. -/
def kCands : List LibEv.PredEqn :=
  choices.map fun x => LibEv.eqPred Srt.k (if x.1 then kNe else kEq) x.1 x.2.1 x.2.2

/-- The sentence is one of the sixteen equations, over the sort variables `R` and `Q0`. -/
noncomputable def predOK (ad : AxiomDecl) : Bool :=
  decide (ad.ax.sortVars = [Rv, LibEv.Q0v]) &&
    (intCands ++ kCands).any fun E => decide (ad.ax.pattern = E.patR c.registryNames)

theorem pred_checked : predText.all predOK = true := by decide +kernel

/-- None of the 16 reads a declaration or an alias. -/
theorem pred_trS : predText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by
  decide +kernel

/-- **Ev for the equality symbols' predicate equations**, for every H. -/
theorem pred_entailed (H : HookParams) : ∀ ad ∈ predText, EntailsAtValues (cH H) ad (trS ad).pat := by
  intro ad had
  rw [of_decide_eq_true (List.all_eq_true.mp pred_trS ad had)]
  have hok := List.all_eq_true.mp pred_checked ad had
  simp only [predOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_append] at hok
  obtain ⟨hsv, E, hE, hp⟩ := hok
  rcases hE with hE | hE
  · simp only [intCands, List.mem_map] at hE
    obtain ⟨x, -, rfl⟩ := hE
    exact LibEv.intEqPred_ev (coreOKH H) (shapesOKH H) x.1 x.2.1 x.2.2 ad hp hsv
  · simp only [kCands, List.mem_map] at hE
    obtain ⟨x, -, rfl⟩ := hE
    exact LibEv.kEqPred_ev (coreOKH H) x.1 x.2.1 x.2.2 ad hp hsv

/-! ## Library: term and function equations (73) -/

theorem ev449 (H : HookParams) : EntailsAtValues (cH H) U.ax449 (trS U.ax449).pat := by
  rw [(by decide +kernel : (trS U.ax449).pat = (trAxiom [] [] U.ax449).pat)]
  exact LibEv.fnB2S_ev (coreOKH H) false U.ax449 (by decide_text_names) (by decide +kernel)

theorem ev450 (H : HookParams) : EntailsAtValues (cH H) U.ax450 (trS U.ax450).pat := by
  rw [(by decide +kernel : (trS U.ax450).pat = (trAxiom [] [] U.ax450).pat)]
  exact LibEv.fnB2S_ev (coreOKH H) true U.ax450 (by decide_text_names) (by decide +kernel)

theorem ev451 (H : HookParams) : EntailsAtValues (cH H) U.ax451 (trS U.ax451).pat := by
  rw [(by decide +kernel : (trS U.ax451).pat = (trAxiom [] [] U.ax451).pat)]
  exact LibEv.fnS2B_ev (coreOKH H) false U.ax451 (by decide_text_names) (by decide +kernel)

theorem ev452 (H : HookParams) : EntailsAtValues (cH H) U.ax452 (trS U.ax452).pat := by
  rw [(by decide +kernel : (trS U.ax452).pat = (trAxiom [] [] U.ax452).pat)]
  exact LibEv.fnS2B_ev (coreOKH H) true U.ax452 (by decide_text_names) (by decide +kernel)

theorem ev453 (H : HookParams) : EntailsAtValues (cH H) U.ax453 (trS U.ax453).pat := by
  rw [(by decide +kernel : (trS U.ax453).pat = (trAxiom [] [] U.ax453).pat)]
  exact LibEv.tmodSmall_ev (coreOKH H) (shapesOKH H) U.ax453 (by decide_text_names) (by decide +kernel)

theorem ev455 (H : HookParams) : EntailsAtValues (cH H) U.ax455 (trS U.ax455).pat := by
  rw [(by decide +kernel : (trS U.ax455).pat = (trAxiom [] [] U.ax455).pat)]
  exact LibEv.addComm_ev (coreOKH H) (shapesOKH H) U.ax455 (by decide_text_names) (by decide +kernel)

theorem ev456 (H : HookParams) : EntailsAtValues (cH H) U.ax456 (trS U.ax456).pat := by
  rw [(by decide +kernel : (trS U.ax456).pat = (trAxiom [] [] U.ax456).pat)]
  exact LibEv.addZero_ev (coreOKH H) (shapesOKH H) U.ax456 (by decide_text_names) (by decide +kernel)

theorem ev457 (H : HookParams) : EntailsAtValues (cH H) U.ax457 (trS U.ax457).pat := by
  rw [(by decide +kernel : (trS U.ax457).pat = (trAxiom [] [] U.ax457).pat)]
  exact LibEv.addLeftComm_ev (coreOKH H) (shapesOKH H) U.ax457 (by decide_text_names) (by decide +kernel)

theorem ev458 (H : HookParams) : EntailsAtValues (cH H) U.ax458 (trS U.ax458).pat := by
  rw [(by decide +kernel : (trS U.ax458).pat = (trAxiom [] [] U.ax458).pat)]
  exact LibEv.addAssocRev_ev (coreOKH H) (shapesOKH H) U.ax458 (by decide_text_names) (by decide +kernel)

theorem ev459 (H : HookParams) : EntailsAtValues (cH H) U.ax459 (trS U.ax459).pat := by
  rw [(by decide +kernel : (trS U.ax459).pat = (trAxiom [] [] U.ax459).pat)]
  exact LibEv.addSubAssoc_ev (coreOKH H) (shapesOKH H) U.ax459 (by decide_text_names) (by decide +kernel)

theorem ev460 (H : HookParams) : EntailsAtValues (cH H) U.ax460 (trS U.ax460).pat := by
  rw [(by decide +kernel : (trS U.ax460).pat = (trAxiom [] [] U.ax460).pat)]
  exact LibEv.addAssoc_ev (coreOKH H) (shapesOKH H) U.ax460 (by decide_text_names) (by decide +kernel)

theorem ev461 (H : HookParams) : EntailsAtValues (cH H) U.ax461 (trS U.ax461).pat := by
  rw [(by decide +kernel : (trS U.ax461).pat = (trAxiom [] [] U.ax461).pat)]
  exact LibEv.subAddComm_ev (coreOKH H) (shapesOKH H) U.ax461 (by decide_text_names) (by decide +kernel)

theorem ev462 (H : HookParams) : EntailsAtValues (cH H) U.ax462 (trS U.ax462).pat := by
  rw [(by decide +kernel : (trS U.ax462).pat = (trAxiom [] [] U.ax462).pat)]
  exact LibEv.subAsAdd_ev (coreOKH H) (shapesOKH H) U.ax462 (by decide_text_names) (by decide +kernel)

theorem ev463 (H : HookParams) : EntailsAtValues (cH H) U.ax463 (trS U.ax463).pat := by
  rw [(by decide +kernel : (trS U.ax463).pat = (trAxiom [] [] U.ax463).pat)]
  exact LibEv.subZero_ev (coreOKH H) (shapesOKH H) U.ax463 (by decide_text_names) (by decide +kernel)

theorem ev464 (H : HookParams) : EntailsAtValues (cH H) U.ax464 (trS U.ax464).pat := by
  rw [(by decide +kernel : (trS U.ax464).pat = (trAxiom [] [] U.ax464).pat)]
  exact LibEv.subAddSwap_ev (coreOKH H) (shapesOKH H) U.ax464 (by decide_text_names) (by decide +kernel)

theorem ev465 (H : HookParams) : EntailsAtValues (cH H) U.ax465 (trS U.ax465).pat := by
  rw [(by decide +kernel : (trS U.ax465).pat = (trAxiom [] [] U.ax465).pat)]
  exact LibEv.subAddAssoc_ev (coreOKH H) (shapesOKH H) U.ax465 (by decide_text_names) (by decide +kernel)

theorem ev466 (H : HookParams) : EntailsAtValues (cH H) U.ax466 (trS U.ax466).pat := by
  rw [(by decide +kernel : (trS U.ax466).pat = (trAxiom [] [] U.ax466).pat)]
  exact LibEv.subSubAssoc_ev (coreOKH H) (shapesOKH H) U.ax466 (by decide_text_names) (by decide +kernel)

theorem ev467 (H : HookParams) : EntailsAtValues (cH H) U.ax467 (trS U.ax467).pat := by
  rw [(by decide +kernel : (trS U.ax467).pat = (trAxiom [] [] U.ax467).pat)]
  exact LibEv.subSubAdd_ev (coreOKH H) (shapesOKH H) U.ax467 (by decide_text_names) (by decide +kernel)

theorem ev468 (H : HookParams) : EntailsAtValues (cH H) U.ax468 (trS U.ax468).pat := by
  rw [(by decide +kernel : (trS U.ax468).pat = (trAxiom [] [] U.ax468).pat)]
  exact LibEv.shlZero_ev (coreOKH H) (shapesOKH H) U.ax468 (by decide_text_names) (by decide +kernel)

theorem ev469 (H : HookParams) : EntailsAtValues (cH H) U.ax469 (trS U.ax469).pat := by
  rw [(by decide +kernel : (trS U.ax469).pat = (trAxiom [] [] U.ax469).pat)]
  exact LibEv.zeroShl_ev (coreOKH H) (shapesOKH H) U.ax469 (by decide_text_names) (by decide +kernel)

theorem ev470 (H : HookParams) : EntailsAtValues (cH H) U.ax470 (trS U.ax470).pat := by
  rw [(by decide +kernel : (trS U.ax470).pat = (trAxiom [] [] U.ax470).pat)]
  exact LibEv.fnLeStr_ev (coreOKH H) (shapesOKH H) U.ax470 (by decide_text_names) (by decide +kernel)

theorem ev471 (H : HookParams) : EntailsAtValues (cH H) U.ax471 (trS U.ax471).pat := by
  rw [(by decide +kernel : (trS U.ax471).pat = (trAxiom [] [] U.ax471).pat)]
  exact LibEv.fnNeBool_ev (coreOKH H) (shapesOKH H) U.ax471 (by decide_text_names) (by decide +kernel)

theorem ev472 (H : HookParams) : EntailsAtValues (cH H) U.ax472 (trS U.ax472).pat := by
  rw [(by decide +kernel : (trS U.ax472).pat = (trAxiom [] [] U.ax472).pat)]
  exact LibEv.fnNeInt_ev (coreOKH H) (shapesOKH H) U.ax472 (by decide_text_names) (by decide +kernel)

theorem ev473 (H : HookParams) : EntailsAtValues (cH H) U.ax473 (trS U.ax473).pat := by
  rw [(by decide +kernel : (trS U.ax473).pat = (trAxiom [] [] U.ax473).pat)]
  exact LibEv.fnNeK_ev (coreOKH H) U.ax473 (by decide_text_names) (by decide +kernel)

theorem ev474 (H : HookParams) : EntailsAtValues (cH H) U.ax474 (trS U.ax474).pat := by
  rw [(by decide +kernel : (trS U.ax474).pat = (trAxiom [] [] U.ax474).pat)]
  exact LibEv.fnNeStr_ev (coreOKH H) (shapesOKH H) U.ax474 (by decide_text_names) (by decide +kernel)

theorem ev475 (H : HookParams) : EntailsAtValues (cH H) U.ax475 (trS U.ax475).pat := by
  rw [(by decide +kernel : (trS U.ax475).pat = (trAxiom [] [] U.ax475).pat)]
  exact LibEv.boolKEq_ev (coreOKH H) (shapesOKH H) (boolBelowH H) U.ax475 (by decide_text_names)
    (by decide +kernel)

theorem ev476 (H : HookParams) : EntailsAtValues (cH H) U.ax476 (trS U.ax476).pat := by
  rw [(by decide +kernel : (trS U.ax476).pat = (trAxiom [] [] U.ax476).pat)]
  exact LibEv.intKEq_ev (coreOKH H) (shapesOKH H) (intBelowH H) U.ax476 (by decide_text_names)
    (by decide +kernel)

theorem ev477 (H : HookParams) : EntailsAtValues (cH H) U.ax477 (trS U.ax477).pat := by
  rw [(by decide +kernel : (trS U.ax477).pat = (trAxiom [] [] U.ax477).pat)]
  exact LibEv.strKEq_ev (coreOKH H) (shapesOKH H) (stringBelowH H) U.ax477 (by decide_text_names) (by decide +kernel)

theorem ev478 (H : HookParams) : EntailsAtValues (cH H) U.ax478 (trS U.ax478).pat := by
  rw [(by decide +kernel : (trS U.ax478).pat = (trAxiom [] [] U.ax478).pat)]
  exact LibEv.fnGeStr_ev (coreOKH H) (shapesOKH H) U.ax478 (by decide_text_names) (by decide +kernel)

theorem ev479 (H : HookParams) : EntailsAtValues (cH H) U.ax479 (trS U.ax479).pat := by
  rw [(by decide +kernel : (trS U.ax479).pat = (trAxiom [] [] U.ax479).pat)]
  exact LibEv.shrZero_ev (coreOKH H) (shapesOKH H) U.ax479 (by decide_text_names) (by decide +kernel)

theorem ev480 (H : HookParams) : EntailsAtValues (cH H) U.ax480 (trS U.ax480).pat := by
  rw [(by decide +kernel : (trS U.ax480).pat = (trAxiom [] [] U.ax480).pat)]
  exact LibEv.zeroShr_ev (coreOKH H) (shapesOKH H) U.ax480 (by decide_text_names) (by decide +kernel)

theorem ev481 (H : HookParams) : EntailsAtValues (cH H) U.ax481 (trS U.ax481).pat := by
  rw [(by decide +kernel : (trS U.ax481).pat = (trAxiom [] [] U.ax481).pat)]
  exact LibEv.fnGtStr_ev (coreOKH H) (shapesOKH H) U.ax481 (by decide_text_names) (by decide +kernel)

theorem ev482 (H : HookParams) : EntailsAtValues (cH H) U.ax482 (trS U.ax482).pat := by
  rw [(by decide +kernel : (trS U.ax482).pat = (trAxiom [] [] U.ax482).pat)]
  exact LibEv.fnAndFalse_ev (coreOKH H) (shapesOKH H) U.ax482 (by decide_text_names) (by decide +kernel)

theorem ev483 (H : HookParams) : EntailsAtValues (cH H) U.ax483 (trS U.ax483).pat := by
  rw [(by decide +kernel : (trS U.ax483).pat = (trAxiom [] [] U.ax483).pat)]
  exact LibEv.bAndTrue_ev (coreOKH H) (shapesOKH H) U.ax483 (by decide_text_names) (by decide +kernel)

theorem ev484 (H : HookParams) : EntailsAtValues (cH H) U.ax484 (trS U.ax484).pat := by
  rw [(by decide +kernel : (trS U.ax484).pat = (trAxiom [] [] U.ax484).pat)]
  exact LibEv.bAndFalse_ev (coreOKH H) (shapesOKH H) U.ax484 (by decide_text_names) (by decide +kernel)

theorem ev485 (H : HookParams) : EntailsAtValues (cH H) U.ax485 (trS U.ax485).pat := by
  rw [(by decide +kernel : (trS U.ax485).pat = (trAxiom [] [] U.ax485).pat)]
  exact LibEv.fnAndTrue_ev (coreOKH H) (shapesOKH H) U.ax485 (by decide +kernel) (by decide_text_names)

theorem ev486 (H : HookParams) : EntailsAtValues (cH H) U.ax486 (trS U.ax486).pat := by
  rw [(by decide +kernel : (trS U.ax486).pat = (trAxiom [] [] U.ax486).pat)]
  exact LibEv.fnAndThenFalse_ev (coreOKH H) (shapesOKH H) U.ax486 (by decide_text_names) (by decide +kernel)

theorem ev487 (H : HookParams) : EntailsAtValues (cH H) U.ax487 (trS U.ax487).pat := by
  rw [(by decide +kernel : (trS U.ax487).pat = (trAxiom [] [] U.ax487).pat)]
  exact LibEv.bAndThenTrue_ev (coreOKH H) (shapesOKH H) U.ax487 (by decide_text_names) (by decide +kernel)

theorem ev488 (H : HookParams) : EntailsAtValues (cH H) U.ax488 (trS U.ax488).pat := by
  rw [(by decide +kernel : (trS U.ax488).pat = (trAxiom [] [] U.ax488).pat)]
  exact LibEv.bAndThenFalse_ev (coreOKH H) (shapesOKH H) U.ax488 (by decide_text_names) (by decide +kernel)

theorem ev489 (H : HookParams) : EntailsAtValues (cH H) U.ax489 (trS U.ax489).pat := by
  rw [(by decide +kernel : (trS U.ax489).pat = (trAxiom [] [] U.ax489).pat)]
  exact LibEv.fnAndThenTrue_ev (coreOKH H) (shapesOKH H) U.ax489 (by decide +kernel) (by decide_text_names)

theorem ev490 (H : HookParams) : EntailsAtValues (cH H) U.ax490 (trS U.ax490).pat := by
  rw [(by decide +kernel : (trS U.ax490).pat = (trAxiom [] [] U.ax490).pat)]
  exact LibEv.fnDivInt_ev (coreOKH H) (shapesOKH H) U.ax490 (by decide_text_names) (by decide +kernel)

theorem ev492 (H : HookParams) : EntailsAtValues (cH H) U.ax492 (trS U.ax492).pat := by
  rw [(by decide +kernel : (trS U.ax492).pat = (trAxiom [] [] U.ax492).pat)]
  exact LibEv.bImpliesFalse_ev (coreOKH H) (shapesOKH H) U.ax492 (by decide_text_names) (by decide +kernel)

theorem ev493 (H : HookParams) : EntailsAtValues (cH H) U.ax493 (trS U.ax493).pat := by
  rw [(by decide +kernel : (trS U.ax493).pat = (trAxiom [] [] U.ax493).pat)]
  exact LibEv.bImpliesTrue_ev (coreOKH H) (shapesOKH H) U.ax493 (by decide_text_names) (by decide +kernel)

theorem ev494 (H : HookParams) : EntailsAtValues (cH H) U.ax494 (trS U.ax494).pat := by
  rw [(by decide +kernel : (trS U.ax494).pat = (trAxiom [] [] U.ax494).pat)]
  exact LibEv.fnImpliesFalse_ev (coreOKH H) (shapesOKH H) U.ax494 (by decide +kernel) (by decide_text_names)

theorem ev495 (H : HookParams) : EntailsAtValues (cH H) U.ax495 (trS U.ax495).pat := by
  rw [(by decide +kernel : (trS U.ax495).pat = (trAxiom [] [] U.ax495).pat)]
  exact LibEv.fnImpliesTrue_ev (coreOKH H) (shapesOKH H) U.ax495 (by decide +kernel) (by decide_text_names)

theorem ev496 (H : HookParams) : EntailsAtValues (cH H) U.ax496 (trS U.ax496).pat := by
  rw [(by decide +kernel : (trS U.ax496).pat = (trAxiom [] [] U.ax496).pat)]
  exact LibEv.emodAsTmod_ev (coreOKH H) (shapesOKH H) U.ax496 (by decide_text_names) (by decide +kernel)

theorem ev497 (H : HookParams) : EntailsAtValues (cH H) U.ax497 (trS U.ax497).pat := by
  rw [(by decide +kernel : (trS U.ax497).pat = (trAxiom [] [] U.ax497).pat)]
  exact LibEv.emodSmall_ev (coreOKH H) (shapesOKH H) U.ax497 (by decide_text_names) (by decide +kernel)

theorem ev498 (H : HookParams) : EntailsAtValues (cH H) U.ax498 (trS U.ax498).pat := by
  rw [(by decide +kernel : (trS U.ax498).pat = (trAxiom [] [] U.ax498).pat)]
  exact LibEv.bOrFalse_ev (coreOKH H) (shapesOKH H) U.ax498 (by decide_text_names) (by decide +kernel)

theorem ev499 (H : HookParams) : EntailsAtValues (cH H) U.ax499 (trS U.ax499).pat := by
  rw [(by decide +kernel : (trS U.ax499).pat = (trAxiom [] [] U.ax499).pat)]
  exact LibEv.bOrTrue_ev (coreOKH H) (shapesOKH H) U.ax499 (by decide_text_names) (by decide +kernel)

theorem ev500 (H : HookParams) : EntailsAtValues (cH H) U.ax500 (trS U.ax500).pat := by
  rw [(by decide +kernel : (trS U.ax500).pat = (trAxiom [] [] U.ax500).pat)]
  exact LibEv.fnOrFalse_ev (coreOKH H) (shapesOKH H) U.ax500 (by decide +kernel) (by decide_text_names)

theorem ev501 (H : HookParams) : EntailsAtValues (cH H) U.ax501 (trS U.ax501).pat := by
  rw [(by decide +kernel : (trS U.ax501).pat = (trAxiom [] [] U.ax501).pat)]
  exact LibEv.fnOrTrue_ev (coreOKH H) (shapesOKH H) U.ax501 (by decide +kernel) (by decide_text_names)

theorem ev502 (H : HookParams) : EntailsAtValues (cH H) U.ax502 (trS U.ax502).pat := by
  rw [(by decide +kernel : (trS U.ax502).pat = (trAxiom [] [] U.ax502).pat)]
  exact LibEv.bOrElseFalse_ev (coreOKH H) (shapesOKH H) U.ax502 (by decide_text_names) (by decide +kernel)

theorem ev503 (H : HookParams) : EntailsAtValues (cH H) U.ax503 (trS U.ax503).pat := by
  rw [(by decide +kernel : (trS U.ax503).pat = (trAxiom [] [] U.ax503).pat)]
  exact LibEv.bOrElseTrue_ev (coreOKH H) (shapesOKH H) U.ax503 (by decide_text_names) (by decide +kernel)

theorem ev504 (H : HookParams) : EntailsAtValues (cH H) U.ax504 (trS U.ax504).pat := by
  rw [(by decide +kernel : (trS U.ax504).pat = (trAxiom [] [] U.ax504).pat)]
  exact LibEv.fnOrElseFalse_ev (coreOKH H) (shapesOKH H) U.ax504 (by decide +kernel) (by decide_text_names)

theorem ev505 (H : HookParams) : EntailsAtValues (cH H) U.ax505 (trS U.ax505).pat := by
  rw [(by decide +kernel : (trS U.ax505).pat = (trAxiom [] [] U.ax505).pat)]
  exact LibEv.fnOrElseTrue_ev (coreOKH H) (shapesOKH H) U.ax505 (by decide +kernel) (by decide_text_names)

theorem ev506 (H : HookParams) : EntailsAtValues (cH H) U.ax506 (trS U.ax506).pat := by
  rw [(by decide +kernel : (trS U.ax506).pat = (trAxiom [] [] U.ax506).pat)]
  exact LibEv.fnXorSame_ev (coreOKH H) (shapesOKH H) U.ax506 (by decide_text_names) (by decide +kernel)

theorem ev507 (H : HookParams) : EntailsAtValues (cH H) U.ax507 (trS U.ax507).pat := by
  rw [(by decide +kernel : (trS U.ax507).pat = (trAxiom [] [] U.ax507).pat)]
  exact LibEv.bXorFalse_ev (coreOKH H) (shapesOKH H) U.ax507 (by decide_text_names) (by decide +kernel)

theorem ev508 (H : HookParams) : EntailsAtValues (cH H) U.ax508 (trS U.ax508).pat := by
  rw [(by decide +kernel : (trS U.ax508).pat = (trAxiom [] [] U.ax508).pat)]
  exact LibEv.fnXorFalse_ev (coreOKH H) (shapesOKH H) U.ax508 (by decide +kernel) (by decide_text_names)

theorem ev509 (H : HookParams) : EntailsAtValues (cH H) U.ax509 (trS U.ax509).pat := by
  rw [(by decide +kernel : (trS U.ax509).pat = (trAxiom [] [] U.ax509).pat)]
  exact LibEv.fnSetUnion_ev (coreOKH H) (shapesOKH H) U.ax509 (by decide_text_names) (by decide +kernel)

theorem ev529 (H : HookParams) : EntailsAtValues (cH H) U.ax529 (trS U.ax529).pat := by
  rw [(by decide +kernel : (trS U.ax529).pat = (trAxiom [] [] U.ax529).pat)]
  exact LibEv.fnBitRange_ev (coreOKH H) (shapesOKH H) U.ax529 (by decide_text_names) (by decide +kernel)

theorem ev555 (H : HookParams) : EntailsAtValues (cH H) U.ax555 (trS U.ax555).pat := by
  rw [(by decide +kernel : (trS U.ax555).pat = (trAxiom [] [] U.ax555).pat)]
  exact LibEv.fnCountNone_ev (coreOKH H) (shapesOKH H) U.ax555 (by decide_text_names) (by decide +kernel)

theorem ev584 (H : HookParams) : EntailsAtValues (cH H) U.ax584 (trS U.ax584).pat := by
  rw [(by decide +kernel : (trS U.ax584).pat = (trAxiom [] [] U.ax584).pat)]
  exact LibEv.fnCharNone_ev (coreOKH H) (shapesOKH H) false U.ax584 (by decide_text_names) (by decide +kernel)

theorem ev596 (H : HookParams) : EntailsAtValues (cH H) U.ax596 (trS U.ax596).pat := by
  rw [(by decide +kernel : (trS U.ax596).pat = (trAxiom [] [] U.ax596).pat)]
  exact LibEv.fnFreshInt_ev (coreOKH H) (shapesOKH H) U.ax596 (by decide_text_names) (by decide +kernel)

theorem ev780 (H : HookParams) : EntailsAtValues (cH H) U.ax780 (trS U.ax780).pat := by
  rw [(by decide +kernel : (trS U.ax780).pat = (trAxiom [] [] U.ax780).pat)]
  exact LibEv.fnMinLt_ev (coreOKH H) (shapesOKH H) U.ax780 (by decide_text_names) (by decide +kernel)

theorem ev781 (H : HookParams) : EntailsAtValues (cH H) U.ax781 (trS U.ax781).pat := by
  rw [(by decide +kernel : (trS U.ax781).pat = (trAxiom [] [] U.ax781).pat)]
  exact LibEv.fnMinGe_ev (coreOKH H) (shapesOKH H) U.ax781 (by decide_text_names) (by decide +kernel)

theorem ev795 (H : HookParams) : EntailsAtValues (cH H) U.ax795 (trS U.ax795).pat := by
  rw [(by decide +kernel : (trS U.ax795).pat = (trAxiom [] [] U.ax795).pat)]
  exact LibEv.fnNotFalse_ev (coreOKH H) U.ax795 (by decide_text_names) (by decide +kernel)

theorem ev796 (H : HookParams) : EntailsAtValues (cH H) U.ax796 (trS U.ax796).pat := by
  rw [(by decide +kernel : (trS U.ax796).pat = (trAxiom [] [] U.ax796).pat)]
  exact LibEv.fnNotTrue_ev (coreOKH H) U.ax796 (by decide_text_names) (by decide +kernel)

theorem ev850 (H : HookParams) : EntailsAtValues (cH H) U.ax850 (trS U.ax850).pat := by
  rw [(by decide +kernel : (trS U.ax850).pat = (trAxiom [] [] U.ax850).pat)]
  exact LibEv.fnPushList_ev (coreOKH H) (shapesOKH H) U.ax850 (by decide_text_names) (by decide +kernel)

theorem ev855 (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Γ (cH H)) (e : Valuation M) (σ : Subst) {a b : String} {k : Int}
    (ha : σ.lookup 0 = some (LibEv.foS a)) (hb : σ.lookup 1 = some (LibEv.foS b)) (hk : σ.lookup 3 = some (int k))
    (hd : b.toList ≠ [] ∨ (a.toList ≠ [] ∧ k ≤ 1))
    (hσ : ∀ i p, LibEv.fnReplace.av[i]? = some p → ∃ v, σ.lookup i = some v ∧ (cH H).sortOf v = some p.2)
    (hag : ∀ i v, i < LibEv.fnReplace.av.length → σ.lookup i = some v → ∀ m,
      m = e.evalEvar ((tableOf U.ax855.ax.sortVars U.ax855.ax.pattern).ev (LibEv.vkey (cH H) LibEv.fnReplace.av i)) ↔
        (den (cH H) v).interpret I e m) : ∀ m, (trS U.ax855).pat.interpret I e m := by
  rw [(by decide +kernel : (trS U.ax855).pat = (trAxiom [] [] U.ax855).pat)]
  exact LibEv.fnReplace_ev (coreOKH H) (shapesOKH H) U.ax855 (by decide_text_names) (by decide +kernel)
    hI e σ ha hb hk hd hσ hag

theorem ev856 (H : HookParams) : EntailsAtValues (cH H) U.ax856 (trS U.ax856).pat := by
  rw [(by decide +kernel : (trS U.ax856).pat = (trAxiom [] [] U.ax856).pat)]
  exact LibEv.fnReplaceOw_ev (coreOKH H) (shapesOKH H) U.ax856 (by decide_text_names) (by decide +kernel)

theorem ev858 (H : HookParams) : EntailsAtValues (cH H) U.ax858 (trS U.ax858).pat := by
  rw [(by decide +kernel : (trS U.ax858).pat = (trAxiom [] [] U.ax858).pat)]
  exact LibEv.fnRepFirst_ev (coreOKH H) (shapesOKH H) U.ax858 (by decide_text_names) (by decide +kernel)

theorem ev859 (H : HookParams) : EntailsAtValues (cH H) U.ax859 (trS U.ax859).pat := by
  rw [(by decide +kernel : (trS U.ax859).pat = (trAxiom [] [] U.ax859).pat)]
  exact LibEv.fnRepFirstNone_ev (coreOKH H) (shapesOKH H) U.ax859 (by decide_text_names) (by decide +kernel)

theorem ev865 (H : HookParams) : EntailsAtValues (cH H) U.ax865 (trS U.ax865).pat := by
  rw [(by decide +kernel : (trS U.ax865).pat = (trAxiom [] [] U.ax865).pat)]
  exact LibEv.fnCharNone_ev (coreOKH H) (shapesOKH H) true U.ax865 (by decide_text_names) (by decide +kernel)

theorem ev867 (H : HookParams) : EntailsAtValues (cH H) U.ax867 (trS U.ax867).pat := by
  rw [(by decide +kernel : (trS U.ax867).pat = (trAxiom [] [] U.ax867).pat)]
  exact LibEv.fnSignExt_ev (coreOKH H) (shapesOKH H) U.ax867 (by decide_text_names) (by decide +kernel)

/-- The 73 sentences of `evN`. -/
noncomputable def evText : List AxiomDecl :=
  [U.ax449, U.ax450, U.ax451, U.ax452, U.ax453, U.ax455, U.ax456, U.ax457, U.ax458, U.ax459,
   U.ax460, U.ax461, U.ax462, U.ax463, U.ax464, U.ax465, U.ax466, U.ax467, U.ax468, U.ax469,
   U.ax470, U.ax471, U.ax472, U.ax473, U.ax474, U.ax475, U.ax476, U.ax477, U.ax478, U.ax479,
   U.ax480, U.ax481, U.ax482, U.ax483, U.ax484, U.ax485, U.ax486, U.ax487, U.ax488, U.ax489,
   U.ax490, U.ax492, U.ax493, U.ax494, U.ax495, U.ax496, U.ax497, U.ax498, U.ax499, U.ax500,
   U.ax501, U.ax502, U.ax503, U.ax504, U.ax505, U.ax506, U.ax507, U.ax508, U.ax509, U.ax529,
   U.ax555, U.ax584, U.ax596, U.ax780, U.ax781, U.ax795, U.ax796, U.ax850, U.ax856,
   U.ax858, U.ax859, U.ax865, U.ax867]

theorem ev_entailed (H : HookParams) : ∀ ad ∈ evText, EntailsAtValues (cH H) ad (trS ad).pat :=
  List.forall_mem_cons.mpr ⟨ev449 H, List.forall_mem_cons.mpr ⟨ev450 H, List.forall_mem_cons.mpr ⟨ev451 H, List.forall_mem_cons.mpr ⟨ev452 H, List.forall_mem_cons.mpr ⟨ev453 H, List.forall_mem_cons.mpr ⟨ev455 H, List.forall_mem_cons.mpr ⟨ev456 H, List.forall_mem_cons.mpr ⟨ev457 H, List.forall_mem_cons.mpr ⟨ev458 H, List.forall_mem_cons.mpr ⟨ev459 H, List.forall_mem_cons.mpr ⟨ev460 H, List.forall_mem_cons.mpr ⟨ev461 H, List.forall_mem_cons.mpr ⟨ev462 H, List.forall_mem_cons.mpr ⟨ev463 H, List.forall_mem_cons.mpr ⟨ev464 H, List.forall_mem_cons.mpr ⟨ev465 H, List.forall_mem_cons.mpr ⟨ev466 H, List.forall_mem_cons.mpr ⟨ev467 H, List.forall_mem_cons.mpr ⟨ev468 H, List.forall_mem_cons.mpr ⟨ev469 H, List.forall_mem_cons.mpr ⟨ev470 H, List.forall_mem_cons.mpr ⟨ev471 H, List.forall_mem_cons.mpr ⟨ev472 H, List.forall_mem_cons.mpr ⟨ev473 H, List.forall_mem_cons.mpr ⟨ev474 H, List.forall_mem_cons.mpr ⟨ev475 H, List.forall_mem_cons.mpr ⟨ev476 H, List.forall_mem_cons.mpr ⟨ev477 H, List.forall_mem_cons.mpr ⟨ev478 H, List.forall_mem_cons.mpr ⟨ev479 H, List.forall_mem_cons.mpr ⟨ev480 H, List.forall_mem_cons.mpr ⟨ev481 H, List.forall_mem_cons.mpr ⟨ev482 H, List.forall_mem_cons.mpr ⟨ev483 H, List.forall_mem_cons.mpr ⟨ev484 H, List.forall_mem_cons.mpr ⟨ev485 H, List.forall_mem_cons.mpr ⟨ev486 H, List.forall_mem_cons.mpr ⟨ev487 H, List.forall_mem_cons.mpr ⟨ev488 H, List.forall_mem_cons.mpr ⟨ev489 H, List.forall_mem_cons.mpr ⟨ev490 H, List.forall_mem_cons.mpr ⟨ev492 H, List.forall_mem_cons.mpr ⟨ev493 H, List.forall_mem_cons.mpr ⟨ev494 H, List.forall_mem_cons.mpr ⟨ev495 H, List.forall_mem_cons.mpr ⟨ev496 H, List.forall_mem_cons.mpr ⟨ev497 H, List.forall_mem_cons.mpr ⟨ev498 H, List.forall_mem_cons.mpr ⟨ev499 H, List.forall_mem_cons.mpr ⟨ev500 H, List.forall_mem_cons.mpr ⟨ev501 H, List.forall_mem_cons.mpr ⟨ev502 H, List.forall_mem_cons.mpr ⟨ev503 H, List.forall_mem_cons.mpr ⟨ev504 H, List.forall_mem_cons.mpr ⟨ev505 H, List.forall_mem_cons.mpr ⟨ev506 H, List.forall_mem_cons.mpr ⟨ev507 H, List.forall_mem_cons.mpr ⟨ev508 H, List.forall_mem_cons.mpr ⟨ev509 H, List.forall_mem_cons.mpr ⟨ev529 H, List.forall_mem_cons.mpr ⟨ev555 H, List.forall_mem_cons.mpr ⟨ev584 H, List.forall_mem_cons.mpr ⟨ev596 H, List.forall_mem_cons.mpr ⟨ev780 H, List.forall_mem_cons.mpr ⟨ev781 H, List.forall_mem_cons.mpr ⟨ev795 H, List.forall_mem_cons.mpr ⟨ev796 H, List.forall_mem_cons.mpr ⟨ev850 H, List.forall_mem_cons.mpr ⟨ev856 H, List.forall_mem_cons.mpr ⟨ev858 H, List.forall_mem_cons.mpr ⟨ev859 H, List.forall_mem_cons.mpr ⟨ev865 H, List.forall_mem_cons.mpr ⟨ev867 H, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-! ## Library: the Bool predicate sentences over set variables (8), at set values -/

theorem ev422 (H : HookParams) : EntailsAtSetValues (cH H) U.ax422 (trS U.ax422).pat := by
  rw [(by decide +kernel : (trS U.ax422).pat = (trAxiom [] [] U.ax422).pat)]
  exact LibEv.boolAndSet_ev (coreOKH H) (shapesOKH H) false U.ax422 (by decide_text_names) (by decide +kernel)

theorem ev423 (H : HookParams) : EntailsAtSetValues (cH H) U.ax423 (trS U.ax423).pat := by
  rw [(by decide +kernel : (trS U.ax423).pat = (trAxiom [] [] U.ax423).pat)]
  exact LibEv.boolOrSet_ev (coreOKH H) (shapesOKH H) false U.ax423 (by decide_text_names) (by decide +kernel)

theorem ev424 (H : HookParams) : EntailsAtSetValues (cH H) U.ax424 (trS U.ax424).pat := by
  rw [(by decide +kernel : (trS U.ax424).pat = (trAxiom [] [] U.ax424).pat)]
  exact LibEv.boolNotSet_ev (coreOKH H) (shapesOKH H) false false U.ax424 (by decide_text_names) (by decide +kernel)

theorem ev425 (H : HookParams) : EntailsAtSetValues (cH H) U.ax425 (trS U.ax425).pat := by
  rw [(by decide +kernel : (trS U.ax425).pat = (trAxiom [] [] U.ax425).pat)]
  exact LibEv.boolNotSet_ev (coreOKH H) (shapesOKH H) true false U.ax425 (by decide_text_names) (by decide +kernel)

theorem ev430 (H : HookParams) : EntailsAtSetValues (cH H) U.ax430 (trS U.ax430).pat := by
  rw [(by decide +kernel : (trS U.ax430).pat = (trAxiom [] [] U.ax430).pat)]
  exact LibEv.boolOrSet_ev (coreOKH H) (shapesOKH H) true U.ax430 (by decide_text_names) (by decide +kernel)

theorem ev431 (H : HookParams) : EntailsAtSetValues (cH H) U.ax431 (trS U.ax431).pat := by
  rw [(by decide +kernel : (trS U.ax431).pat = (trAxiom [] [] U.ax431).pat)]
  exact LibEv.boolNotSet_ev (coreOKH H) (shapesOKH H) false true U.ax431 (by decide_text_names) (by decide +kernel)

theorem ev436 (H : HookParams) : EntailsAtSetValues (cH H) U.ax436 (trS U.ax436).pat := by
  rw [(by decide +kernel : (trS U.ax436).pat = (trAxiom [] [] U.ax436).pat)]
  exact LibEv.boolAndSet_ev (coreOKH H) (shapesOKH H) true U.ax436 (by decide_text_names) (by decide +kernel)

theorem ev437 (H : HookParams) : EntailsAtSetValues (cH H) U.ax437 (trS U.ax437).pat := by
  rw [(by decide +kernel : (trS U.ax437).pat = (trAxiom [] [] U.ax437).pat)]
  exact LibEv.boolNotSet_ev (coreOKH H) (shapesOKH H) true true U.ax437 (by decide_text_names) (by decide +kernel)

/-- The eight sentences over set variables. -/
noncomputable def setText : List AxiomDecl :=
  [U.ax422, U.ax423, U.ax424, U.ax425, U.ax430, U.ax431, U.ax436, U.ax437]

/-! ## Library: `replaceAll` (1917) and `rfindChar` (1893), under `libAdmitted` -/

theorem ev857 (H : HookParams) (hA : (cH H).libAdmitted) : EntailsAtValues (cH H) U.ax857 (trS U.ax857).pat := by
  rw [(by decide +kernel : (trS U.ax857).pat = (trAxiom [] [] U.ax857).pat)]
  exact LibEv.fnReplaceAll_ev (coreOKH H) (shapesOKH H) hA.2.2.2.2.2.1 U.ax857 (by decide_text_names) (by decide +kernel)

theorem ev864 (H : HookParams) (hA : (cH H).libAdmitted) : EntailsAtValues (cH H) U.ax864 (trS U.ax864).pat := by
  rw [(by decide +kernel : (trS U.ax864).pat = (trAxiom [] [] U.ax864).pat)]
  exact LibEv.fnRfindChar_ev (coreOKH H) (shapesOKH H) hA.2.2.1 U.ax864 (by decide_text_names) (by decide +kernel)

theorem ev857_lib : EntailsAtValues (cH HookParams.lib) U.ax857 (trS U.ax857).pat :=
  ev857 HookParams.lib (libAdmitted_lib_of_coreOK RefKk.coreOK_defn)

theorem ev864_lib : EntailsAtValues (cH HookParams.lib) U.ax864 (trS U.ax864).pat :=
  ev864 HookParams.lib (libAdmitted_lib_of_coreOK RefKk.coreOK_defn)

/-- The two sentences under `libAdmitted`. -/
noncomputable def admText : List AxiomDecl := [U.ax857, U.ax864]

/-! ## The class -/

/-- **Ev for the library sentences over element variables**: the 16 predicate equations and the 73
term and function equations, for every H. -/
theorem lib_entailed (H : HookParams) : ∀ ad ∈ predText ++ evText, EntailsAtValues (cH H) ad (trS ad).pat :=
  fun ad had => (List.mem_append.mp had).elim (pred_entailed H ad) (ev_entailed H ad)

/-- **The library sentences over set variables are entailed at set values**, for every H. -/
theorem libSet_entailed (H : HookParams) : ∀ ad ∈ setText, EntailsAtSetValues (cH H) ad (trS ad).pat :=
  List.forall_mem_cons.mpr ⟨ev422 H, List.forall_mem_cons.mpr ⟨ev423 H, List.forall_mem_cons.mpr ⟨ev424 H, List.forall_mem_cons.mpr ⟨ev425 H, List.forall_mem_cons.mpr ⟨ev430 H, List.forall_mem_cons.mpr ⟨ev431 H, List.forall_mem_cons.mpr ⟨ev436 H, List.forall_mem_cons.mpr ⟨ev437 H, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

/-- **`replaceAll`'s and `rfindChar`'s equations**, for every H meeting `libAdmitted`. -/
theorem libA_entailed (H : HookParams) (hA : (cH H).libAdmitted) :
    ∀ ad ∈ admText, EntailsAtValues (cH H) ad (trS ad).pat :=
  List.forall_mem_cons.mpr ⟨ev857 H hA, List.forall_mem_cons.mpr ⟨ev864 H hA, fun _ h => nomatch h⟩⟩

/-- The 99 library sentences tied here; with 855 and 554 (test/TieKkCountEmpty.lean) the class's list
(test/TieKk.lean `classes`) in another order. -/
theorem lib_indices : (predText ++ evText ++ setText ++ admText).map (·.index) =
    [414, 415, 416, 417, 418, 419, 420, 421, 426, 427, 428, 429, 432, 433, 434, 435, 449, 450, 451, 452,
     453, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473,
     474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 492, 493, 494,
     495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 529, 555, 584, 596, 780,
     781, 795, 796, 850, 856, 858, 859, 865, 867, 422, 423, 424, 425, 430, 431, 436, 437, 857, 864] := by
  decide +kernel

end KCore.TieKkAtValues

/-- info: 'KCore.TieKkAtValues.fnFun_at_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.fnFun_at_values
/-- info: 'KCore.TieKkAtValues.fun_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.fun_entailed
/-- info: 'KCore.TieKkAtValues.funS_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.funS_entailed
/-- info: 'KCore.TieKkAtValues.funS_lib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.funS_lib
/-- info: 'KCore.TieKkAtValues.laws_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.laws_entailed
/-- info: 'KCore.TieKkAtValues.lib_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.lib_entailed
/-- info: 'KCore.TieKkAtValues.libSet_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.libSet_entailed
/-- info: 'KCore.TieKkAtValues.libA_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.libA_entailed
/-- info: 'KCore.TieKkAtValues.ev857_lib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.ev857_lib
/-- info: 'KCore.TieKkAtValues.ev864_lib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.TieKkAtValues.ev864_lib
