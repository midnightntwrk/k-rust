/-
  The no-direction sentences of e2-cells-stream.kompile.kore, 45 of the 63 of the class of its tie
  (`test/TieE2CellsStream.lean`, `classes`), in one model of the theory, for every interpretation
  H of the parameters: the equations that define a generated symbol (the cell initializers, the
  counter's getter, the sorts' projections), the `functional` axioms of the constants `#stdin`
  (2615), `#stdout` (2616) and `initGeneratedCounterCell` (2705) and the `functional` axioms of
  the hooked functions `#traceK` (2622), `_&Int_` (2653), `_-Map_` (2658), `_xorInt_` (2697),
  `_|Int_` (2699), `updateMap` (2755), `~Int_` (2756) and `_<=Map_` (2660), which Γ lacks and the
  text gives no equation. Run from the package root: `lake env lean -j1
  test/GenEqsNodirE2CellsStream.lean`.

  The text is the construct fixture e2-cells-stream, `configuration <t> <k> $PGM:Exp </k> <in
  stream="stdin"> .List </in> <out stream="stdout"> .List </out> </t>`, by K 7.1.337's kompile.
  The kernel checks the equation field of the four segments used by the model against the
  account's scan at the context of the whole user module. The model reads the listed equations and those of `order`'s constants
  from the scan's blocks that hold exactly them (`eqsN`, a sublist of `S.eqs`: `eqsN_sub`); the
  names `E` that `envOf` gives (computed, not checked here) are data for the checks (`nodSentEqB`
  reads them), and the instance holds whatever names they read.

  The sentences are named by index (`AxiomDecl.index`, the text's axiom numbers): `eqIdx` the
  equations (as `Parse.scanEqn` reads each), `funIdx` the constants' `functional` axioms
  (`GenEqs.nodFunctional?`), `funAtIdx` and `funValIdx` the `functional` axioms of symbols Γ lacks
  (`GenEqs.nodFunctionalAt?`). They are a sublist of the no-direction class of the tie
  (`listed_sub`), each applies a symbol Γ lacks (`listed_absent`), and `sents` are the user
  module's axioms of these indices (`sents_eq`).

  Not listed: 2603, the `functional` axiom of `#log`, which the checks do not take; 2604, the
  `functional` axiom of `#logToFile`, which the checks do not take; 2613, the `functional` axiom
  of `#remove`, which the checks do not take; 2614, the `functional` axiom of `#stderr`, not a
  constant initializer's the checks take; 2621, the `functional` axiom of `#trace`, which the
  checks do not take; 2736, of none of the shapes the instance reads; 2811, an equation of `#open`
  that is no initializer's, projection's or getter's the checks take; 2812, an equation of
  `#stderr` that is no initializer's, projection's or getter's the checks take; 2813, the equation
  of `#stdin`, a constant of `order` whose equation the model reads, but no initializer's,
  projection's or getter's, the equations `nodSentEqB` takes; 2814, the equation of `#stdout`, a
  constant of `order` whose equation the model reads, but no initializer's, projection's or
  getter's, the equations `nodSentEqB` takes; 2828, of none of the shapes the instance reads;
  2865, an equation of `_dividesInt_` that is no initializer's, projection's or getter's the
  checks take; 2887, an equation of `findChar`, which a symbol of the semantics bears; 2954, an
  equation of `ite{K}` that is no initializer's, projection's or getter's the checks take; 2955,
  an equation of `ite{K}` that is no initializer's, projection's or getter's the checks take;
  2960, an equation of `project:#tempFile:fd` that is no initializer's, projection's or getter's
  the checks take; 2961, an equation of `project:#tempFile:path` that is no initializer's,
  projection's or getter's the checks take; 2962, an equation of `project:#unknownIOError:errno`
  that is no initializer's, projection's or getter's the checks take.

  K-IO's four equations and `#stderr`'s `functional` axiom, which `nodir_instance` does not list
  (2811 to 2814 and 2614 above), hold with the 45 in one model (`kio_instance`, the last section,
  written by hand and not by the generator): Γ lacks `#open(_)`, `#open(_,_)`, `#stdin`, `#stdout`
  and `#stderr` (`kio_lacked`), the model gives `#stderr` the value `2`, `#open(_,_)` any partial
  function `g` into `IOInt` and `#open(_)` the function `g(·, "r+")`, and reads `#stdin` and
  `#stdout` from their equations as `nodir_instance` does. The shapes of the five sentences
  (`kio_text`) and the values of the domain values (`kio_dv`) are written out and checked by the
  kernel against the text.

  The declared symbols Γ lacks (`lackedDeclared`, decided by the kernel on the text's declarations:
  `lackedDeclared_eq`) are 47 declarations of domains.md: 42 hooked ones, 4 of them with sort
  parameters, and `#open(_)`, `#stderr`, `#stdin`, `#stdout` and `_dividesInt_`
  (`lackedDeclared_split`). The same model gives K-IO's 17 hooked ones beside `#open(_,_)` and
  `#traceK` (`kioHooked`: `#accept`, `#close`, `#lock`, `#log`, `#logToFile`, `#mkstemp`, `#putc`,
  `#read`, `#remove`, `#seek`, `#seekEnd`, `#shutdownWrite`, `#system`, `#tell`, `#time`, `#trace`,
  `#unlock`) any family `gs` of partial functions into their declared sorts (`kioHooked_decl`), and
  the `functional` axioms 2603 (`#log`), 2604 (`#logToFile`), 2613 (`#remove`) and 2621 (`#trace`),
  each `∃y:K. y = L(x̄)` (`kil_text`), hold in it where `gs` has a value everywhere at these four;
  the family that gives them the empty K and the others no value is one (`kilGs`).

  Nothing here writes a right side, a value or a `G` by hand but the values of `fv` and that section's. The model is
  the arm's (`GenEqs.model_with_inits_arm`): `G` read from the equations along the cell tree
  (`GenEqs.armG`), the getter and the projections by `GenEqs.armBase`. The names are the constants
  the initializers apply (`orderConsts`), then the tree's initializers bottom up (`order`:
  `order_eq`) and the listed equations' other symbols, each borne by no symbol of the semantics
  (`GenEqs.nodLackedB`), so that no premise of the theory names it. Γ lacks the hooked functions
  and the text gives them no equation, so a model may give each any total function into its sort:
  this one gives `#traceK`, `_&Int_`, `_-Map_`, `_xorInt_`, `_|Int_`, `updateMap` and `~Int_`
  their first argument and `_<=Map_` the value `false` (`GenEqs.nod_instance_funv_lacked`). The
  sorts of each right side are read from the text (`GenEqs.nodTy`, `nodR`) and checked
  (`nodOrderB`), and each listed equation is one of the shapes `GenEqs.nod_eqB` takes
  (`nodSentEqB`): so each holds at every list of values of its variables' sorts (`GenEqs.NodEqn`).
  The checks read no interpretation, so they are decided once on the data and the model is had for
  every H (`GenEqs.nod_instance_funv_lacked_withHooks`), with `FnHyp` under every H as the tie has
  it (`fnHypH`).

  The decisions read names by their codes where they compare them with Γ's symbols (`gSymCodes`,
  `KoreAML.Distinct.strCode`), read the names' sorts from a table checked once (`tbl_ok`,
  `GenEqs.nodR_eq_tbl`) rather than reading the tree below each name again, and are cut into
  blocks.
-/
import KcoreSpec.TieCmd
import KcoreSpec.GenEqsNodirFunLacked
import KcoreSpec.GenEqsNodirTbl
import KcoreSpec.GenEqsNodirChecks

set_option autoImplicit false
set_option maxRecDepth 1000000

open KCore KCore.Parse KCore.GenEqs

namespace GenEqsNodirE2CellsStream

kore_term kore from "f2-examples/e2-cells-stream.kompile.kore" cut [50, 100, 150, 200, 250, 300, 350, 400, 450, 500, 550, 600, 650, 700, 750, 800, 850, 900, 950, 1000, 1050, 1100, 1150, 1200, 1250, 1300, 1350, 1400, 1450, 1500, 1550, 1600, 1650, 1700, 1750, 1800, 1850, 1900, 1950, 2000, 2050, 2100, 2150, 2200, 2250, 2300, 2350, 2400, 2450, 2500, 2550, 2600, 2650, 2700, 2750, 2800, 2850, 2900, 2950, 3000, 3050, 3100, 3145, 3147, 3150, 3200, 3222, 3229, 3250, 3295, 3308, 3309, 3323]
parse_stages stage from "f2-examples/e2-cells-stream.kompile.kore" cut [50, 100, 150, 200, 250, 300, 350, 400, 450, 500, 550, 600, 650, 700, 750, 800, 850, 900, 950, 1000, 1050, 1100, 1150, 1200, 1250, 1300, 1350, 1400, 1450, 1500, 1550, 1600, 1650, 1700, 1750, 1800, 1850, 1900, 1950, 2000, 2050, 2100, 2150, 2200, 2250, 2300, 2350, 2400, 2450, 2500, 2550, 2600, 2650, 2700, 2750, 2800, 2850, 2900, 2950, 3000, 3050, 3100, 3145, 3147, 3150, 3200, 3222, 3229, 3250, 3295, 3308, 3309, 3323] scan_blocks [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  prod_blocks [] rule_blocks [] event_blocks [] clause_blocks []
definition_of defn from "f2-examples/e2-cells-stream.kompile.kore"
user_axioms U from "f2-examples/e2-cells-stream.kompile.kore" module "E2-CELLS-STREAM"

/-! ## The text and its scan, as the account reads them -/

/-- The user module: the text's last. -/
noncomputable abbrev m : Kore.Module := kore.modules.getLastD default
/-- The account's scan of the user module. -/
noncomputable abbrev S : Scan := scan m.sentences
/-- The names `envOf` gives, computed: data for the checks. -/
noncomputable abbrev E : Env := stage.env

theorem last_eq : kore.modules.getLast? = some m := by kernel_rfl

/-- The scan's equations of the sentences 2813 to 2814: the constants'. -/
noncomputable def eqsConst : List RawEqn := stage.scan63.eqs
/-- The scan's equations of the sentences 2890 to 2896: the initializers' and the getter's. -/
noncomputable def eqsInit : List RawEqn := stage.scan67.eqs
/-- The scan's equations of the sentences 2963 to 2975: the projections'. -/
noncomputable def eqsProj : List RawEqn := stage.scan70.eqs
/-- The scan's equations of the sentences 2977 to 2990: the projections'. -/
noncomputable def eqsProj2 : List RawEqn := stage.scan72.eqs
/-- The equations the model reads: the listed equations and those of `order`'s constants, as the account's scan reads them. -/
noncomputable def eqsN : List RawEqn := eqsConst ++ (eqsInit ++ (eqsProj ++ eqsProj2))

private def keepSeg (i : Nat) := [63, 67, 70, 72].contains i
private noncomputable def blockEqs (ss : List Kore.Sentence) := (scanWith (scanCtx m.sentences) ss).eqs

/-- **The equations the model reads are among the account's.** -/
theorem eqsN_sub : eqsN.Sublist S.eqs := by
  have sel : (kore.segs.zipIdx.filter (fun p => keepSeg p.2)).map Prod.fst =
      [kore.seg63, kore.seg67, kore.seg70, kore.seg72] := by kernel_rfl
  have h := selectedEqs_sublist kore.segs keepSeg
  rw [sel] at h
  change (blockEqs kore.seg63 ++ (blockEqs kore.seg67 ++
    (blockEqs kore.seg70 ++ (blockEqs kore.seg72 ++ [])))).Sublist S.eqs at h
  rw [show blockEqs kore.seg63 = eqsConst by kernel_rfl, show blockEqs kore.seg67 = eqsInit by kernel_rfl,
    show blockEqs kore.seg70 = eqsProj by kernel_rfl, show blockEqs kore.seg72 = eqsProj2 by kernel_rfl,
    List.append_nil] at h
  exact h

/-- The axioms of the user module, in text order. -/
theorem userAxioms_eq : kore.axiomDecls.filter (·.module == "E2-CELLS-STREAM") = U.all := by kernel_rfl

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

set_option maxHeartbeats 1000000 in
theorem coreOK : c.coreOK = true := by decide_cheap

/-- No parameter of the definition is an open generator. -/
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

/-! ## `FnHyp` under every H, as the tie has it -/

def callOrder : List Nat := [401, 402]

theorem term_named : c.rankObligations callOrder ++ c.decObligationsL = [] := by decide +kernel
theorem total_named : c.totalObligationsRP callOrder [] = [] := by decide +kernel
theorem agree_named : c.agreeObligationsI = [] := by decide +kernel
theorem match_named : c.matchObligationsL = ([] : List (Nat × Nat)) := by decide +kernel

theorem obl_nil (H : HookParams) : FnObligations (cH H) callOrder [] :=
  FnObligations.of_nil
    (by rw [Semantics.rankObligations_withHooks, Semantics.decObligationsL_withHooks]; exact term_named)
    ((Semantics.totalObligationsRP_withHooks _ H _ _).trans total_named)
    ((Det.Semantics.agreeObligationsI_withHooks _ H).trans agree_named)
    ((Det.Semantics.matchObligationsL_withHooks _ H).trans match_named)

theorem fnHypH (H : HookParams) : FnHyp (cH H) := fnHyp_withHooks coreOK (Semantics.rightHeld_of_valued (by decide +kernel)) H
  ParamsTotal.nil (obl_nil H)


/-! ## The listed sentences -/

/-- The initializers' and the getter's equations. -/
def eqIdxInit : List Nat := [2890, 2891, 2892, 2893, 2894, 2895, 2896]
/-- The projections' equations. -/
def eqIdxProj : List Nat := [2963, 2964, 2965, 2966, 2967, 2968, 2969, 2970, 2971, 2972, 2973, 2974, 2975, 2977, 2978, 2979, 2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987, 2988, 2989, 2990]
/-- The equations: the initializers' and the getter's, then the projections'. -/
def eqIdx : List Nat := [2890, 2891, 2892, 2893, 2894, 2895, 2896, 2963, 2964, 2965, 2966, 2967, 2968, 2969, 2970, 2971, 2972, 2973, 2974, 2975, 2977, 2978, 2979, 2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987, 2988, 2989, 2990]
/-- The `functional` axioms of the constants of `order`. -/
def funIdx : List Nat := [2615, 2616, 2705]
/-- The `functional` axioms of `#traceK`, `_&Int_`, `_-Map_`, `_xorInt_`, `_|Int_`, `updateMap` and `~Int_`. -/
def funAtIdx : List Nat := [2622, 2653, 2658, 2697, 2699, 2755, 2756]
/-- The `functional` axiom of `_<=Map_`. -/
def funValIdx : List Nat := [2660]
def listed : List Nat := [2615, 2616, 2622, 2653, 2658, 2660, 2697, 2699, 2705, 2755, 2756, 2890, 2891, 2892, 2893, 2894, 2895, 2896, 2963, 2964, 2965, 2966, 2967, 2968, 2969, 2970, 2971, 2972, 2973, 2974, 2975, 2977, 2978, 2979, 2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987, 2988, 2989, 2990]

/-- The no-direction class of the tie (`test/TieE2CellsStream.lean`, `classes`). -/
def nodirClass : List Nat := [2603, 2604, 2613, 2614, 2615, 2616, 2621, 2622, 2653, 2658, 2660, 2697, 2699, 2705, 2736, 2755, 2756, 2811, 2812, 2813, 2814, 2828, 2865, 2887, 2890, 2891, 2892, 2893, 2894, 2895, 2896, 2954, 2955, 2960, 2961, 2962, 2963, 2964, 2965, 2966, 2967, 2968, 2969, 2970, 2971, 2972, 2973, 2974, 2975, 2977, 2978, 2979, 2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987, 2988, 2989, 2990]

theorem listed_eq : listed.isPerm (eqIdx ++ funIdx ++ funAtIdx ++ funValIdx) = true := by decide +kernel

/-- **The listed sentences are a sublist of the tie's no-direction class.** -/
theorem listed_sub : listed.Sublist nodirClass := by decide

/-- The listed sentences of the user module, in text order. -/
noncomputable def sents : List KoreAML.AxiomDecl := [U.ax2615, U.ax2616, U.ax2622, U.ax2653, U.ax2658, U.ax2660, U.ax2697, U.ax2699, U.ax2705, U.ax2755, U.ax2756, U.ax2890, U.ax2891, U.ax2892, U.ax2893, U.ax2894, U.ax2895, U.ax2896, U.ax2963, U.ax2964, U.ax2965, U.ax2966, U.ax2967, U.ax2968, U.ax2969, U.ax2970, U.ax2971, U.ax2972, U.ax2973, U.ax2974, U.ax2975, U.ax2977, U.ax2978, U.ax2979, U.ax2980, U.ax2981, U.ax2982, U.ax2983, U.ax2984, U.ax2985, U.ax2986, U.ax2987, U.ax2988, U.ax2989, U.ax2990]

/-- The indices of the listed ranges. -/
def listedRange (i : Nat) : Bool := i == 2615 || i == 2616 || i == 2622 || i == 2653 || i == 2658 || i == 2660 ||
  i == 2697 || i == 2699 || i == 2705 || i == 2755 || i == 2756 || (2890 ≤ i && i ≤ 2896) || (2963 ≤ i && i ≤ 2975) ||
  (2977 ≤ i && i ≤ 2990)

/-- **`sents` are the user module's axioms of the listed indices.** -/
theorem sents_eq : U.all.filter (fun ad => listedRange ad.index) = sents := by kernel_rfl
theorem sents_idx : sents.map (·.index) = listed := by kernel_rfl


/-! ## Names by their codes -/

/-- The registry and definition supply the code at each symbol number. -/
noncomputable def gSymCodes : List Nat :=
  (Faithful.kernelSyms c).map fun k => (Faithful.symCodesCD c).getD k.name 1

theorem gSymCodes_eq : (Faithful.kernelSyms c).map
    (fun k => KoreAML.Distinct.strCode (c.symName k.name)) = gSymCodes :=
  Faithful.symCodesOf_regCD c

private theorem decodedHeads :
    ((Faithful.kernelSyms c).filterMap fun k => (instDecode? (c.symName k.name)).map Prod.fst) =
      ["Lblite", "Lblite"] := by decide +kernel

/-- Membership counts both numbered names and decoded heads of sorted instances. -/
theorem lacked_codes (n : String) :
    nodLackedB c n = (n != "inj" && n != "Lblite" && !gSymCodes.contains (KoreAML.Distinct.strCode n)) := by
  rw [nodLackedB_codes, decodedHeads]
  by_cases hn : n = "Lblite" <;> simp [hn, gSymCodes]

set_option maxHeartbeats 4000000 in
/-- Each listed sentence applies a head whose name the model may assign. -/
theorem listed_absent : sents.all (fun ad => !(appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true := by
  apply listed_absent_of_lacked
  rw [show nodLackedB c = _ from funext lacked_codes]
  decide_all_blocks 10 3

/-! ## The arm on the tree -/

/-- The presentation's cell tree. -/
noncomputable def cells : List Cell := Cell.all defn.pres.topCell
/-- The constants the initializers' right sides apply, each borne by no symbol of the semantics
and given an equation by the text. -/
def orderConsts : List String := ["Lbl'Hash'stdin'Unds'K-IO'Unds'Int", "Lbl'Hash'stdout'Unds'K-IO'Unds'Int"]
/-- The constants, then the tree's initializers, bottom up, written out. -/
def order : List String := ["Lbl'Hash'stdin'Unds'K-IO'Unds'Int", "Lbl'Hash'stdout'Unds'K-IO'Unds'Int", "LblinitGeneratedCounterCell", "LblinitOutCell", "LblinitInCell", "LblinitKCell", "LblinitTCell", "LblinitGeneratedTopCell"]
/-- `order` is the constants, then the presentation's tree's initializers, bottom up. -/
theorem order_eq : orderConsts ++ (cells.map (·.initLabel c)).reverse = order := by decide +kernel
/-- The symbols of the listed equations outside `order`: the getter and the projections. -/
def others : List String := ["LblgetGeneratedCounterCell", "Lblproject'Coln'Bool", "Lblproject'Coln'Exp", "Lblproject'Coln'Float", "Lblproject'Coln'GeneratedCounterCell", "Lblproject'Coln'GeneratedCounterCellOpt", "Lblproject'Coln'GeneratedTopCell", "Lblproject'Coln'GeneratedTopCellFragment", "Lblproject'Coln'IOError", "Lblproject'Coln'IOFile", "Lblproject'Coln'IOInt", "Lblproject'Coln'IOString", "Lblproject'Coln'InCell", "Lblproject'Coln'InCellOpt", "Lblproject'Coln'K", "Lblproject'Coln'KCell", "Lblproject'Coln'KCellOpt", "Lblproject'Coln'KItem", "Lblproject'Coln'List", "Lblproject'Coln'Map", "Lblproject'Coln'OutCell", "Lblproject'Coln'OutCellOpt", "Lblproject'Coln'Set", "Lblproject'Coln'Stream", "Lblproject'Coln'String", "Lblproject'Coln'TCell", "Lblproject'Coln'TCellFragment", "Lblproject'Coln'TCellOpt"]
def names : List String := order ++ others

/-- **Each name is borne by no symbol of the semantics**, so no premise of the theory names it. -/
theorem names_ok : names.all (nodLackedB c) = true := by
  rw [show nodLackedB c = _ from funext lacked_codes]; decide +kernel


theorem rank : armRankB order eqsN = true := by decide +kernel
theorem hord : order.all names.contains = true := by decide +kernel
theorem fixed_ok : nodFixedB c = true := by decide +kernel

/-- The names' sorts at the tree's initializers, written out (`tbl_ok`). -/
def tblL : List (String × Option (Srt × Bool)) := [("Lbl'Hash'stdin'Unds'K-IO'Unds'Int", some (3, true)), ("Lbl'Hash'stdout'Unds'K-IO'Unds'Int", some (3, true)), ("LblinitGeneratedCounterCell", some (19, true)), ("LblinitOutCell", some (37, false)), ("LblinitInCell", some (35, false)), ("LblinitKCell", some (33, false)), ("LblinitTCell", some (30, false)), ("LblinitGeneratedTopCell", some (17, false))]
def tf (n : String) : Option (Srt × Bool) := (tblL.find? (·.1 == n)).bind (·.2)

/-- **The table gives each initializer its right side's sort read through the table.** -/
theorem tbl_ok : nodTblB c names eqsN order tf = true := by
  unfold nodTblB; decide_all_blocks 187 0
/-- **The names' sorts are the table's.** -/
theorem nodR_eq : nodR c names eqsN order = nodRTbl c eqsN order tf := nodR_eq_tbl rank tbl_ok


/-- **The right sides are of the names' sorts** (`nodR`, read from the text). -/
theorem sorts_ok : nodOrderB c names eqsN order = true := by
  unfold nodOrderB; rw [nodR_eq]; decide_all_blocks 187 0


set_option maxHeartbeats 4000000 in
/-- **Each listed equation is one the lemmas hold of.** -/
theorem eqs_ok : eqIdx.all (nodSentEqB E.N E.src eqsN c cells names order sents) = true := by
  rw [show eqIdx = eqIdxInit ++ eqIdxProj from rfl]
  unfold nodSentEqB nodEqB
  rw [nodR_eq, List.all_append, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · decide_all_blocks 703 0
  · decide_all_blocks 97 0


/-- **Each listed `functional` axiom of a constant is a constant's of `order`, of its right side's
sort.** -/
theorem funs_ok : funIdx.all (nodSentFunB c eqsN names order sents) = true := by decide +kernel

/-- `#traceK`, `_&Int_`, `_-Map_`, `_xorInt_`, `_|Int_`, `updateMap` and `~Int_` are given their first argument. -/
def fs : List (String × Nat) :=
  [("Lbl'Hash'traceK", 1),
   ("Lbl'UndsAnd-'Int'Unds'", 2),
   ("Lbl'Unds'-Map'UndsUnds'MAP'Unds'Map'Unds'Map'Unds'Map", 2),
   ("Lbl'Unds'xorInt'Unds'", 2),
   ("Lbl'UndsPipe'Int'Unds'", 2),
   ("LblupdateMap'LParUndsCommUndsRParUnds'MAP'Unds'Map'Unds'Map'Unds'Map", 2),
   ("Lbl'Tild'Int'Unds'", 1)]
/-- `_<=Map_` is given the value `false`. -/
def fv : List (String × Nat × GroundTerm) :=
  [("Lbl'Unds-LT-Eqls'Map'UndsUnds'MAP'Unds'Bool'Unds'Map'Unds'Map", 2, .dv Srt.bool (.bool false))]

/-- **The hooked functions are none of the names, and each is borne by no symbol of the
semantics.** -/
theorem fs_ok : nodFunsLackedB c names fs fv = true := by
  unfold nodFunsLackedB; rw [show nodLackedB c = _ from funext lacked_codes]; decide +kernel
/-- **The `functional` axioms of `#traceK`, `_&Int_`, `_-Map_`, `_xorInt_`, `_|Int_`, `updateMap` and `~Int_`: their first variable is of their sort.** -/
theorem funAt_ok : funAtIdx.all (nodSentFunAtB c fs sents) = true := by decide +kernel
/-- **The `functional` axiom of `_<=Map_`: `false` is of its sort.** -/
theorem funVal_ok : funValIdx.all (nodSentFunValB c fs fv sents) = true := by decide +kernel


/-- **For every H, one model of `Γc ∪ Γstep` of `c.withHooks H`, whose steps at configurations
are `Step`'s, in which each of the 45 listed sentences of the no-direction class holds**: each listed equation at every
list of values of its variables' sorts, each listed `functional` axiom of a constant, and the
`functional` axioms of the hooked functions at every list of values of their variables' sorts;
read as the account reads the text. Unlike the sibling instances it does not state `envOf m S = .ok E`:
the instance holds at any names the checks read (`nod_instance_funv_lacked_withHooks` is parametric in
them), and no consumer reads that conjunct. -/
theorem nodir_instance (H : HookParams) :
    kore.modules.getLast? = some m ∧ eqsN.Sublist S.eqs ∧ listed.Sublist nodirClass ∧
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
  refine ⟨last_eq, eqsN_sub, listed_sub, I, h1, h2, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨ad, ha, rest⟩ := h3 i hi; exact ⟨ad, hU ad ha, rest⟩
  · obtain ⟨ad, ha, rest⟩ := h4 i hi; exact ⟨ad, hU ad ha, rest⟩
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨ad, ha, rest⟩ := h5 i hi; exact ⟨ad, hU ad ha, rest⟩
    · obtain ⟨ad, ha, rest⟩ := h6 i hi; exact ⟨ad, hU ad ha, rest⟩

/-- info: 'GenEqsNodirE2CellsStream.nodir_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodir_instance

/-! ## K-IO's equations -/

/-- `#open(_)`, `#open(_,_)`, `#stdin`, `#stdout` and `#stderr` of K-IO, as the text declares them. -/
def openOne : String := "Lbl'Hash'open'LParUndsRParUnds'K-IO'Unds'IOInt'Unds'String"
def openTwo : String := "Lbl'Hash'open'LParUndsCommUndsRParUnds'K-IO'Unds'IOInt'Unds'String'Unds'String"
def stdinN : String := "Lbl'Hash'stdin'Unds'K-IO'Unds'Int"
def stdoutN : String := "Lbl'Hash'stdout'Unds'K-IO'Unds'Int"
def stderrN : String := "Lbl'Hash'stderr'Unds'K-IO'Unds'Int"
/-- The names the model is given beside the instance's: `#open(_)`, `#open(_,_)` and `#stderr`. -/
def kioNames : List String := [openOne, openTwo, stderrN]
/-- The sort `IOInt`, the result sort of `#open`. -/
def ioInt : Srt := 14
theorem ioInt_name : c.sortName ioInt = "IOInt" := by decide +kernel
/-- The value of `"r+"`. -/
def rPlus : GroundTerm := .dv Srt.string (.tok "r+")
def intV (i : Int) : GroundTerm := .dv Srt.int (.int i)

/-- **Γ lacks the five symbols**: each is borne by no symbol of the semantics. -/
theorem kio_lacked : [openOne, openTwo, stdinN, stdoutN, stderrN].all (nodLackedB c) = true := by
  rw [show nodLackedB c = _ from funext lacked_codes]; decide +kernel

/-- The three names are none of the instance's names, of `fs` or of `fv`. -/
theorem kio_fresh : kioNames.all (fun n => !names.contains n && (fs.find? (·.1 == n)).isNone &&
    (fv.find? (·.1 == n)).isNone) = true := by decide +kernel

/-- An equation of the shape `L() = \dv{S}(text)`. -/
def constDvB (L : String) (S : Kore.KSort) (text : String) (e : RawEqn) : Bool :=
  e.fn == L && decide (e.pats = [] ∧ e.rhs = .dv S text)

/-- The variable of `#open(_)`'s equation. -/
def varS : Kore.EVar := ⟨⟨⟨"VarS"⟩⟩, KoreAML.srt "String"⟩

/-- **The four equations and `#stderr`'s `functional` axiom, as the account's scan reads them**:
2811 is `#open(S) = #open(S, "r+")`, 2812 to 2814 are `#stderr = 2`, `#stdin = 0`, `#stdout = 1`,
2614 is `∃y:Int. y = #stderr`. -/
theorem kio_text :
    (scanEqn (.axiom U.ax2811.ax)).any (fun e => e.fn == openOne &&
      decide (e.pats = [.var (.evar varS)] ∧
        e.rhs = .app ⟨⟨openTwo⟩⟩ [] [.var (.evar varS), .dv (KoreAML.srt "String") "r+"])) = true ∧
    (scanEqn (.axiom U.ax2812.ax)).any (constDvB stderrN (KoreAML.srt "Int") "2") = true ∧
    (scanEqn (.axiom U.ax2813.ax)).any (constDvB stdinN (KoreAML.srt "Int") "0") = true ∧
    (scanEqn (.axiom U.ax2814.ax)).any (constDvB stdoutN (KoreAML.srt "Int") "1") = true ∧
    nodFunctional? U.ax2614.ax = some (stderrN, KoreAML.srt "Int") := by decide +kernel

/-- **The domain values of the equations' right sides**, read at their sorts. -/
theorem kio_dv :
    armDv c (KoreAML.srt "String") "r+" = some rPlus ∧ armDv c (KoreAML.srt "Int") "2" = some (intV 2) ∧
    armDv c (KoreAML.srt "Int") "0" = some (intV 0) ∧ armDv c (KoreAML.srt "Int") "1" = some (intV 1) := by
  decide +kernel

/-- **The model's equations of `#stdin` and `#stdout` are the text's**: the equation the arm reads
for each constant has no pattern and the domain value of 2813 and 2814 as its right side. -/
theorem kio_look :
    (armLook order eqsN stdinN).any (constDvB stdinN (KoreAML.srt "Int") "0") = true ∧
    (armLook order eqsN stdoutN).any (constDvB stdoutN (KoreAML.srt "Int") "1") = true := by decide +kernel

/-- The arities with the three names': `#open(_,_)` of two arguments, `#open(_)` of one, `#stderr` of none. -/
def kioAr (ar : String → Nat) (n : String) : Nat :=
  if n = openTwo then 2 else if n = openOne then 1 else if n = stderrN then 0 else ar n

/-- The names' values with the three names': `#open(_,_)` is `g`, `#open(_)` is `g` at its argument
and `"r+"`, `#stderr` is `2`. -/
def kioG (g : GroundTerm → GroundTerm → Option GroundTerm) (G : String → List GroundTerm → Option GroundTerm) :
    String → List GroundTerm → Option GroundTerm := fun n ws =>
  if n = openTwo then (match ws with
    | [a, b] => g a b
    | _ => none)
  else if n = openOne then (match ws with
    | [a] => g a rPlus
    | _ => none)
  else if n = stderrN then some (intV 2)
  else G n ws

/-- A name of the instance is none of the three. -/
theorem kio_ne {n : String} (hn : nodFunValN names fs fv n) : n ≠ openTwo ∧ n ≠ openOne ∧ n ≠ stderrN := by
  have h1 : ¬ nodFunValN names fs fv openTwo := by decide +kernel
  have h2 : ¬ nodFunValN names fs fv openOne := by decide +kernel
  have h3 : ¬ nodFunValN names fs fv stderrN := by decide +kernel
  exact ⟨fun h => h1 (h ▸ hn), fun h => h2 (h ▸ hn), fun h => h3 (h ▸ hn)⟩

theorem kio_any {o : Option RawEqn} {p : RawEqn → Bool} (h : o.any p = true) : ∃ e, o = some e ∧ p e = true := by
  cases o with
  | none => cases h
  | some e => exact ⟨e, rfl, h⟩

theorem constDvB_spec {L : String} {S : Kore.KSort} {text : String} {e : RawEqn} (h : constDvB L S text e = true) :
    e.fn = L ∧ e.pats = [] ∧ e.rhs = .dv S text := by
  unfold constDvB at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The arities of the constants `#stdin` and `#stdout`, and that each is a name of the instance. -/
theorem kio_consts : names.contains stdinN = true ∧ names.contains stdoutN = true ∧
    nodFunValAr fs fv (armAr eqsN) stdinN = 0 ∧ nodFunValAr fs fv (armAr eqsN) stdoutN = 0 := by decide +kernel

/-! ## The declarations Γ lacks, and K-IO's hooked ones in the model -/

/-- The text's symbol declarations that are hooked or carry a `Source` and whose name no symbol of Γ
bears, in text order: 47 declarations of domains.md (the text has no other hooked or `Source`d
declaration Γ lacks). -/
def lackedDeclared : List String :=
  ["Lbl'Hash'accept'LParUndsRParUnds'K-IO'Unds'IOInt'Unds'Int",
   "Lbl'Hash'close'LParUndsRParUnds'K-IO'Unds'K'Unds'Int",
   "Lbl'Hash'lock'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int",
   "Lbl'Hash'log",
   "Lbl'Hash'logToFile",
   "Lbl'Hash'mkstemp'LParUndsRParUnds'K-IO'Unds'IOFile'Unds'String",
   "Lbl'Hash'open'LParUndsRParUnds'K-IO'Unds'IOInt'Unds'String",
   "Lbl'Hash'open'LParUndsCommUndsRParUnds'K-IO'Unds'IOInt'Unds'String'Unds'String",
   "Lbl'Hash'putc'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int",
   "Lbl'Hash'read'LParUndsCommUndsRParUnds'K-IO'Unds'IOString'Unds'Int'Unds'Int",
   "Lbl'Hash'remove'LParUndsRParUnds'K-IO'Unds'K'Unds'String",
   "Lbl'Hash'seek'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int",
   "Lbl'Hash'seekEnd'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int",
   "Lbl'Hash'shutdownWrite'LParUndsRParUnds'K-IO'Unds'K'Unds'Int",
   "Lbl'Hash'stderr'Unds'K-IO'Unds'Int",
   "Lbl'Hash'stdin'Unds'K-IO'Unds'Int",
   "Lbl'Hash'stdout'Unds'K-IO'Unds'Int",
   "Lbl'Hash'system'LParUndsRParUnds'K-IO'Unds'KItem'Unds'String",
   "Lbl'Hash'tell'LParUndsRParUnds'K-IO'Unds'IOInt'Unds'Int",
   "Lbl'Hash'time'LParRParUnds'K-IO'Unds'Int",
   "Lbl'Hash'trace",
   "Lbl'Hash'traceK",
   "Lbl'Hash'unlock'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int",
   "Lbl'Hash'unparseKORE'LParUndsRParUnds'K-REFLECTION'Unds'String'Unds'Sort",
   "LblBase2String'LParUndsCommUndsRParUnds'STRING-COMMON'Unds'String'Unds'Int'Unds'Int",
   "LblFloatFormat",
   "LblList'Coln'getMInt",
   "LblList'Coln'setMInt",
   "LblMap'Coln'choice",
   "LblSet'Coln'choice",
   "LblString2Float'LParUndsRParUnds'STRING-COMMON'Unds'Float'Unds'String",
   "Lbl'UndsAnd-'Int'Unds'",
   "Lbl'Unds'-Map'UndsUnds'MAP'Unds'Map'Unds'Map'Unds'Map",
   "Lbl'Unds-LT-Eqls'Map'UndsUnds'MAP'Unds'Bool'Unds'Map'Unds'Map",
   "Lbl'Unds'dividesInt'UndsUnds'INT-COMMON'Unds'Bool'Unds'Int'Unds'Int",
   "Lbl'Unds'xorInt'Unds'",
   "Lbl'UndsPipe'Int'Unds'",
   "LblcategoryChar'LParUndsRParUnds'STRING-COMMON'Unds'String'Unds'String",
   "LbldirectionalityChar'LParUndsRParUnds'STRING-COMMON'Unds'String'Unds'String",
   "Lblkeys'Unds'list'LParUndsRParUnds'MAP'Unds'List'Unds'Map",
   "LblnewUUID'Unds'STRING-COMMON'Unds'String",
   "LblrandInt'LParUndsRParUnds'INT-COMMON'Unds'Int'Unds'Int",
   "LblsizeMInt",
   "LblsrandInt'LParUndsRParUnds'INT-COMMON'Unds'K'Unds'Int",
   "LblupdateMap'LParUndsCommUndsRParUnds'MAP'Unds'Map'Unds'Map'Unds'Map",
   "Lblvalues'LParUndsRParUnds'MAP'Unds'List'Unds'Map",
   "Lbl'Tild'Int'Unds'"]

def dividesIntN : String := "Lbl'Unds'dividesInt'UndsUnds'INT-COMMON'Unds'Bool'Unds'Int'Unds'Int"

/-- **The declared symbols Γ lacks are those 47.** -/
theorem lackedDeclared_eq :
    (kore.symbolDecls.filter (fun sd => nodLackedB c sd.name &&
      (sd.hooked || sd.attributes.contains "org'Stop'kframework'Stop'attributes'Stop'Source"))).map (·.name) =
      lackedDeclared := by
  rw [show nodLackedB c = _ from funext lacked_codes]; decide +kernel

/-- **Of the 47, 42 are hooked (4 of them with sort parameters) and 5 are not**: `#open(_)`,
`#stderr`, `#stdin`, `#stdout` and `_dividesInt_`, none with sort parameters. -/
theorem lackedDeclared_split :
    lackedDeclared.length = 47 ∧
    (kore.symbolDecls.filter (fun sd => lackedDeclared.contains sd.name && sd.hooked)).length = 42 ∧
    (kore.symbolDecls.filter (fun sd => lackedDeclared.contains sd.name && sd.hooked && !sd.params.isEmpty)).length = 4 ∧
    (kore.symbolDecls.filter (fun sd => lackedDeclared.contains sd.name && !sd.hooked)).map
      (fun sd => (sd.name, sd.params.isEmpty)) =
      [(openOne, true), (stderrN, true), (stdinN, true), (stdoutN, true), (dividesIntN, true)] := by
  decide +kernel

/-- K-IO's hooked declarations that Γ lacks, beside `#open(_,_)` and `#traceK`. -/
def acceptN : String := "Lbl'Hash'accept'LParUndsRParUnds'K-IO'Unds'IOInt'Unds'Int"
def closeN : String := "Lbl'Hash'close'LParUndsRParUnds'K-IO'Unds'K'Unds'Int"
def lockN : String := "Lbl'Hash'lock'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int"
def logN : String := "Lbl'Hash'log"
def logToFileN : String := "Lbl'Hash'logToFile"
def mkstempN : String := "Lbl'Hash'mkstemp'LParUndsRParUnds'K-IO'Unds'IOFile'Unds'String"
def putcN : String := "Lbl'Hash'putc'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int"
def readN : String := "Lbl'Hash'read'LParUndsCommUndsRParUnds'K-IO'Unds'IOString'Unds'Int'Unds'Int"
def removeN : String := "Lbl'Hash'remove'LParUndsRParUnds'K-IO'Unds'K'Unds'String"
def seekN : String := "Lbl'Hash'seek'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int"
def seekEndN : String := "Lbl'Hash'seekEnd'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int"
def shutdownWriteN : String := "Lbl'Hash'shutdownWrite'LParUndsRParUnds'K-IO'Unds'K'Unds'Int"
def systemN : String := "Lbl'Hash'system'LParUndsRParUnds'K-IO'Unds'KItem'Unds'String"
def tellN : String := "Lbl'Hash'tell'LParUndsRParUnds'K-IO'Unds'IOInt'Unds'Int"
def timeN : String := "Lbl'Hash'time'LParRParUnds'K-IO'Unds'Int"
def traceN : String := "Lbl'Hash'trace"
def unlockN : String := "Lbl'Hash'unlock'LParUndsCommUndsRParUnds'K-IO'Unds'K'Unds'Int'Unds'Int"
/-- `#traceK`, a symbol of `fs`. -/
def traceKN : String := "Lbl'Hash'traceK"
/-- The sorts `IOFile` and `IOString`. -/
def ioFile : Srt := 13
def ioString : Srt := 15

/-- The hooked declarations with their numbers of arguments and result sorts. -/
def kioHooked : List (String × Nat × Srt) :=
  [(acceptN, 1, ioInt),
   (closeN, 1, Srt.k),
   (lockN, 2, Srt.k),
   (logN, 1, Srt.k),
   (logToFileN, 2, Srt.k),
   (mkstempN, 1, ioFile),
   (putcN, 2, Srt.k),
   (readN, 2, ioString),
   (removeN, 1, Srt.k),
   (seekN, 2, Srt.k),
   (seekEndN, 2, Srt.k),
   (shutdownWriteN, 1, Srt.k),
   (systemN, 1, Srt.kitem),
   (tellN, 1, ioInt),
   (timeN, 0, Srt.int),
   (traceN, 1, Srt.k),
   (unlockN, 2, Srt.k)]
/-- Those the text declares `total`, each of the sort K: `#log`, `#logToFile`, `#remove`, `#trace`. -/
def kioTotal : List (String × Nat × Srt) :=
  [(logN, 1, Srt.k), (logToFileN, 2, Srt.k), (removeN, 1, Srt.k), (traceN, 1, Srt.k)]

/-- **`kioHooked` is as the text declares**: each a hooked symbol without sort parameters, of that
number of arguments and that result sort. -/
theorem kioHooked_decl : kioHooked.all (fun p => kore.symbolDecls.any (fun sd => sd.name == p.1 && sd.hooked &&
    sd.params.isEmpty && sd.args.length == p.2.1 && armSrt c sd.result == some p.2.2)) = true := by decide +kernel

/-- **Γ lacks K-IO's hooked declarations** `kioHooked` names, and `#traceK`. -/
theorem kil_lacked :
    [acceptN, closeN, lockN, logN, logToFileN, mkstempN, putcN, readN, removeN, seekN, seekEndN,
      shutdownWriteN, systemN, tellN, timeN, traceN, traceKN, unlockN].all (nodLackedB c) = true := by
  rw [show nodLackedB c = _ from funext lacked_codes]; decide +kernel

theorem kil_tbl_lacked : kioHooked.all (fun p => nodLackedB c p.1) = true := by
  rw [show nodLackedB c = _ from funext lacked_codes]; decide +kernel

/-- The names of `kioHooked` are apart, none is a name of the instance, of `fs`, of `fv` or of
`kioNames`, and those of `kioTotal` are among them. -/
theorem kil_self : ∀ p ∈ kioHooked, kioHooked.find? (·.1 == p.1) = some p := by decide +kernel
theorem kil_fresh : kioHooked.all (fun p => !names.contains p.1 && (fs.find? (·.1 == p.1)).isNone &&
    (fv.find? (·.1 == p.1)).isNone && !kioNames.contains p.1) = true := by decide +kernel
theorem kil_total : ∀ p ∈ kioTotal, p ∈ kioHooked ∧ p.2.2 = Srt.k := by decide +kernel

theorem kil_none {n : String} (hn : nodFunValN names fs fv n ∨ n ∈ kioNames) :
    kioHooked.find? (·.1 == n) = none := by
  apply List.find?_eq_none.mpr
  intro p hp he
  have hpn : p.1 = n := beq_iff_eq.mp he
  have h := List.all_eq_true.mp kil_fresh p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [hpn] at h1 h2 h3 h4
  rcases hn with (hn | hn | hn) | hn
  · rw [h1] at hn; cases hn
  · rw [h2] at hn; cases hn
  · rw [h3] at hn; cases hn
  · rw [List.contains_iff_mem.mpr hn] at h4; cases h4

/-- The arities with `kioHooked`'s. -/
def kilAr (ar : String → Nat) (n : String) : Nat :=
  match kioHooked.find? (·.1 == n) with
  | some p => p.2.1
  | none => ar n

/-- The names' values with `kioHooked`'s: each is `gs` at its name. -/
def kilG (gs G : String → List GroundTerm → Option GroundTerm) : String → List GroundTerm → Option GroundTerm :=
  fun n ws => match kioHooked.find? (·.1 == n) with
    | some _ => gs n ws
    | none => G n ws

/-- The sort K, as the `functional` axioms name it, and the empty K, a value of it. -/
theorem kil_srtK : armSrt c (KoreAML.srt "K") = some Srt.k ∧ c.sortOf (.ctor dotk []) = some Srt.k := by
  decide +kernel

/-- A `functional` axiom `∃y:K. y = L(x₁, …, xₙ)` of the symbol and number of arguments of `p`. -/
def kilFunB (p : String × Nat × Srt) (q : String × List Kore.EVar × Kore.KSort) : Bool :=
  q.1 == p.1 && q.2.1.length == p.2.1 && decide (q.2.2 = KoreAML.srt "K")

/-- **The `functional` axioms of `#log` (2603), `#logToFile` (2604), `#remove` (2613) and `#trace`
(2621), as the text states them**: each `∃y:K. y = L(x₁, …, xₙ)`. -/
theorem kil_text :
    (nodFunctionalAt? U.ax2603.ax).any (kilFunB (logN, 1, Srt.k)) = true ∧
    (nodFunctionalAt? U.ax2604.ax).any (kilFunB (logToFileN, 2, Srt.k)) = true ∧
    (nodFunctionalAt? U.ax2613.ax).any (kilFunB (removeN, 1, Srt.k)) = true ∧
    (nodFunctionalAt? U.ax2621.ax).any (kilFunB (traceN, 1, Srt.k)) = true := by decide +kernel

/-- **The `functional` axiom of a symbol of `kioHooked` of the sort K holds** in a model that gives
it a function with a value at every list of arguments. -/
theorem kil_fun (H : HookParams) {N : String → Prop} {ar : String → Nat}
    {gs G : String → List GroundTerm → Option GroundTerm} {I : ML.Interpretation KoreAML.Sym Faithful.Model.Elem}
    (hM : InitModel (cH H) N (kilAr ar) (kilG gs G) I) (hN : ∀ p ∈ kioHooked, N p.1)
    (hgs : ∀ p ∈ kioHooked, ∀ ws v, gs p.1 ws = some v → c.sortOf v = some p.2.2)
    {p : String × Nat × Srt} (hp : p ∈ kioHooked) (hk : p.2.2 = Srt.k) (ht : ∀ ws, ∃ v, gs p.1 ws = some v)
    {o : Option (String × List Kore.EVar × Kore.KSort)} (ho : o.any (kilFunB p) = true) :
    ∃ xs S, o = some (p.1, xs, S) ∧ NodFunAt (cH H) I p.1 xs S := by
  cases o with
  | none => cases ho
  | some q =>
    obtain ⟨L, xs, S⟩ := q
    simp only [Option.any_some, kilFunB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
    obtain ⟨⟨hL, hlen⟩, hS⟩ := ho
    subst hL hS
    refine ⟨xs, _, rfl, ?_⟩
    intro ws hws s hs y
    have hsk : s = Srt.k := by
      have h1 : armSrt (cH H) (KoreAML.srt "K") = armSrt c (KoreAML.srt "K") := rfl
      rw [h1, kil_srtK.1] at hs; exact (Option.some.inj hs).symm
    subst hsk
    obtain ⟨v, hv⟩ := ht ws
    have hvs : (cH H).sortOf v = some Srt.k := by
      rw [Semantics.sortOf_withHooks c H noRaw, ← hk]; exact hgs p hp ws v hv
    have hfind := kil_self p hp
    have hl : ws.length = kilAr ar p.1 := by
      simp only [kilAr, hfind]; exact (nodVals_sorts hws).2.trans hlen
    have e : kilG gs G p.1 ws = some v := by simp only [kilG, hfind]; exact hv
    have hden : DenV (cH H) I (KoreAML.appList (KoreAML.sym (.symbol p.1)) (ws.map (den (cH H)))) v :=
      ⟨⟨_, hvs⟩, fun ρ m => (hM.names p.1 (hN p hp) ws hl (nodVals_sorted hws) ρ m).trans (by rw [e]; simp)⟩
    exact hM.functional hden hvs y

/-- **For every H, every partial function `g` into `IOInt` and every family `gs` of partial
functions into the declared sorts with a value everywhere at the `total` ones, one model of
`Γc ∪ Γstep` of `c.withHooks H`, whose steps at configurations are `Step`'s, in which `#open(_,_)`
is `g`, each hooked symbol of `kioHooked` is `gs` at its name, the 45 listed sentences hold, K-IO's
four equations and `#stderr`'s `functional` axiom hold, and the `functional` axioms of `#log`,
`#logToFile`, `#remove` and `#trace` hold**: 2811 (`#open(S) = #open(S, "r+")`), 2812
(`#stderr = 2`), 2813 (`#stdin = 0`) and 2814 (`#stdout = 1`) at every list of values of their
variables' sorts, 2614 (`∃y:Int. y = #stderr`), and 2603, 2604, 2613 and 2621
(`∃y:K. y = L(x₁, …, xₙ)`) at every list of values of their variables' sorts. Γ lacks `#open(_)`,
`#open(_,_)`, `#stdin`, `#stdout` and `#stderr` (the first conjunct) and K-IO's other hooked
declarations it does not apply (the second), and the text states nothing of a hooked one but its
declaration and, of the four `total` ones, that it has one value of the sort K: the model gives
them any such `g` and `gs`, and 2811 holds whatever `g` is. -/
theorem kio_instance (H : HookParams) (g : GroundTerm → GroundTerm → Option GroundTerm)
    (hg : ∀ a b v, g a b = some v → c.sortOf v = some ioInt)
    (gs : String → List GroundTerm → Option GroundTerm)
    (hgs : ∀ p ∈ kioHooked, ∀ ws v, gs p.1 ws = some v → c.sortOf v = some p.2.2)
    (htot : ∀ p ∈ kioTotal, ∀ ws, ∃ v, gs p.1 ws = some v) :
    [openOne, openTwo, stdinN, stdoutN, stderrN].all (nodLackedB c) = true ∧
    [acceptN, closeN, lockN, logN, logToFileN, mkstempN, putcN, readN, removeN, seekN, seekEndN,
      shutdownWriteN, systemN, tellN, timeN, traceN, traceKN, unlockN].all (nodLackedB c) = true ∧
    ∃ I : ML.Interpretation KoreAML.Sym Faithful.Model.Elem,
      (I ⊧ᴵP (Faithful.Γc (cH H) ∪ Faithful.Γstep (cH H))) ∧
      (∀ x y : Config (cH H), Step (cH H) x y ↔ ¬ (I ⊧ᴵ (den (cH H) x.val ⇒ ∼ KoreAML.sNext (den (cH H) y.val)))) ∧
      (∀ i ∈ eqIdx, ∃ ad ∈ U.all, ad.index = i ∧ ∃ e, scanEqn (.axiom ad.ax) = some e ∧ NodEqn (cH H) I e) ∧
      (∀ i ∈ funIdx, ∃ ad ∈ U.all, ad.index = i ∧ ∃ L S, nodFunctional? ad.ax = some (L, S) ∧ NodFun (cH H) I L S) ∧
      (∀ i ∈ funAtIdx ++ funValIdx, ∃ ad ∈ U.all, ad.index = i ∧ ∃ L xs S, nodFunctionalAt? ad.ax = some (L, xs, S) ∧
        NodFunAt (cH H) I L xs S) ∧
      (∃ e, scanEqn (.axiom U.ax2811.ax) = some e ∧ e.fn = openOne ∧ NodEqn (cH H) I e) ∧
      (∃ e, scanEqn (.axiom U.ax2812.ax) = some e ∧ e.fn = stderrN ∧ NodEqn (cH H) I e) ∧
      (∃ e, scanEqn (.axiom U.ax2813.ax) = some e ∧ e.fn = stdinN ∧ NodEqn (cH H) I e) ∧
      (∃ e, scanEqn (.axiom U.ax2814.ax) = some e ∧ e.fn = stdoutN ∧ NodEqn (cH H) I e) ∧
      (∃ S, nodFunctional? U.ax2614.ax = some (stderrN, S) ∧ NodFun (cH H) I stderrN S) ∧
      (∀ a b : GroundTerm, (∃ s, (cH H).sortOf a = some s) → (∃ s, (cH H).sortOf b = some s) → ∀ ρ m,
        (KoreAML.appList (KoreAML.sym (.symbol openTwo)) [den (cH H) a, den (cH H) b]).interpret I ρ m ↔
          ∃ v, g a b = some v ∧ m = .val v) ∧
      (∃ xs S, nodFunctionalAt? U.ax2603.ax = some (logN, xs, S) ∧ NodFunAt (cH H) I logN xs S) ∧
      (∃ xs S, nodFunctionalAt? U.ax2604.ax = some (logToFileN, xs, S) ∧ NodFunAt (cH H) I logToFileN xs S) ∧
      (∃ xs S, nodFunctionalAt? U.ax2613.ax = some (removeN, xs, S) ∧ NodFunAt (cH H) I removeN xs S) ∧
      (∃ xs S, nodFunctionalAt? U.ax2621.ax = some (traceN, xs, S) ∧ NodFunAt (cH H) I traceN xs S) ∧
      (∀ p ∈ kioHooked, ∀ ws : List GroundTerm, ws.length = p.2.1 → (∀ w ∈ ws, ∃ s, (cH H).sortOf w = some s) →
        ∀ ρ m, (KoreAML.appList (KoreAML.sym (.symbol p.1)) (ws.map (den (cH H)))).interpret I ρ m ↔
          ∃ v, gs p.1 ws = some v ∧ m = .val v) := by
  refine ⟨kio_lacked, kil_lacked, ?_⟩
  have hc : (cH H).coreOK = true := (Semantics.coreOK_withHooks c H).trans coreOK
  have hlk : ∀ n, nodLackedB (cH H) n = nodLackedB c n := nodLackedB_withHooks c H
  have hso : (cH H).sortOf = c.sortOf := Semantics.sortOf_withHooks c H noRaw
  have hdv : ∀ S t, armDv (cH H) S t = armDv c S t := armDv_withHooks c H noRaw
  obtain ⟨dR, d2, d0, d1⟩ := kio_dv
  obtain ⟨t2811, t2812, t2813, t2814, t2614⟩ := kio_text
  obtain ⟨hnin, hnout, harin, harout⟩ := kio_consts
  let G0 := nodFunValG fs fv (armGOf (cH H) eqsN names order (armBase (cH H) eqsN))
  let ar0 := nodFunValAr fs fv (armAr eqsN)
  let N : String → Prop := fun n => nodFunValN names fs fv n ∨ n ∈ kioNames
  have hN : ∀ n, N n → (∀ φ, (Faithful.Γc (cH H) ∪ Faithful.Γstep (cH H)) φ → KoreAML.Sym.symbol n ∉ psyms φ) ∧
      unresolvedB (cH H) n = true := by
    rintro n (hn | hn)
    · exact nodFunValN_free hc (by rw [show nodLackedB (cH H) = nodLackedB c from funext hlk]; exact names_ok)
        ((nodFunsLackedB_withHooks c H names fs fv).trans fs_ok) n hn
    · refine nodLacked_free hc ?_
      rw [hlk]
      have := List.all_eq_true.mp kio_lacked n (by revert hn; simp only [kioNames, List.mem_cons, List.mem_nil_iff, or_false]; rintro (h | h | h) <;> simp [h])
      exact this
  let N2 : String → Prop := fun n => N n ∨ (kioHooked.find? (·.1 == n)).isSome = true
  have hN2 : ∀ n, N2 n → (∀ φ, (Faithful.Γc (cH H) ∪ Faithful.Γstep (cH H)) φ → KoreAML.Sym.symbol n ∉ psyms φ) ∧
      unresolvedB (cH H) n = true := by
    rintro n (hn | hn)
    · exact hN n hn
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hn
      have hpn : p.1 = n := by have := List.find?_some hp; exact beq_iff_eq.mp this
      refine nodLacked_free hc ?_
      rw [hlk, ← hpn]
      exact List.all_eq_true.mp kil_tbl_lacked p (List.mem_of_find?_eq_some hp)
  obtain ⟨I, hM2, hstep⟩ := model_with_inits_arm (cH H) hc (fnHypH H) N2 (kilAr (kioAr ar0)) (kilG gs (kioG g G0)) hN2
  have hM : InitModel (cH H) N (kioAr ar0) (kioG g G0) I :=
    nodFun_restrict hM2 (fun n hn => Or.inl hn)
      (fun n hn => by simp only [kilAr, kil_none hn])
      (fun n hn => funext fun ws => by simp only [kilG, kil_none hn])
  have hN2t : ∀ p ∈ kioHooked, N2 p.1 := fun p hp => Or.inr (by rw [kil_self p hp]; rfl)
  obtain ⟨t2603, t2604, t2613, t2621⟩ := kil_text
  have hM' : InitModel (cH H) (nodFunValN names fs fv) ar0 G0 I :=
    nodFun_restrict hM (fun n hn => Or.inl hn)
      (fun n hn => by obtain ⟨h1, h2, h3⟩ := kio_ne hn; simp only [kioAr, h1, h2, h3, ite_false])
      (fun n hn => funext fun ws => by obtain ⟨h1, h2, h3⟩ := kio_ne hn; simp only [kioG, h1, h2, h3, ite_false])
  obtain ⟨h3, h4, h5, h6⟩ := nod_funv_lacked_of_model_withHooks c coreOK noRaw E.N E.src eqsN cells names order sents
    eqIdx funIdx fs fv funAtIdx funValIdx rank hord sorts_ok fixed_ok eqs_ok funs_ok fs_ok funAt_ok funVal_ok H hM'
  have hU : ∀ ad ∈ sents, ad ∈ U.all := fun ad h => by
    rw [← sents_eq] at h; exact (List.mem_filter.mp h).1
  -- the three names, and the two constants of `order`, in the model
  have nOne : N openOne := Or.inr (by decide)
  have nTwo : N openTwo := Or.inr (by decide)
  have nErr : N stderrN := Or.inr (by decide)
  have gErr : kioG g G0 stderrN [] = some (intV 2) := by
    simp [kioG, stderrN, openTwo, openOne]
  have constG : ∀ {n : String} {i : Int}, names.contains n = true → ar0 n = 0 →
      (armLook order eqsN n).any (constDvB n (KoreAML.srt "Int") (toString i)) = true →
      armDv c (KoreAML.srt "Int") (toString i) = some (intV i) →
      N n ∧ kioAr ar0 n = 0 ∧ kioG g G0 n [] = some (intV i) := by
    intro n i hn har hl hd
    have hNn : nodFunValN names fs fv n := Or.inl hn
    obtain ⟨h1, h2, h3⟩ := kio_ne hNn
    obtain ⟨e, he, hsh⟩ := kio_any hl
    obtain ⟨-, hp, hr⟩ := constDvB_spec hsh
    obtain ⟨f1, f2⟩ := nodFunVal_find_none fs_ok hn
    refine ⟨Or.inl hNn, by simp only [kioAr, h1, h2, h3, ite_false]; exact har, ?_⟩
    simp only [kioG, h1, h2, h3, ite_false]
    show nodFunValG fs fv _ n [] = _
    simp only [nodFunValG, f1, f2]
    rw [nod_order_dv rank he hp hr, hdv, hd]
  obtain ⟨hl0, hl1⟩ := kio_look
  obtain ⟨nIn, aIn, gIn⟩ := constG (i := 0) hnin harin hl0 d0
  obtain ⟨nOut, aOut, gOut⟩ := constG (i := 1) hnout harout hl1 d1
  refine ⟨I, hM.sat, hstep, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ad, ha, rest⟩ := h3 i hi; exact ⟨ad, hU ad ha, rest⟩
  · obtain ⟨ad, ha, rest⟩ := h4 i hi; exact ⟨ad, hU ad ha, rest⟩
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨ad, ha, rest⟩ := h5 i hi; exact ⟨ad, hU ad ha, rest⟩
    · obtain ⟨ad, ha, rest⟩ := h6 i hi; exact ⟨ad, hU ad ha, rest⟩
  · obtain ⟨e, he, hsh⟩ := kio_any t2811
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh
    obtain ⟨hfn, hp, hr⟩ := hsh
    refine ⟨e, he, hfn, ?_⟩
    refine nod_alias_dv_eqn hM hc hp hr (by decide) (hfn ▸ nOne) nTwo (by rw [hfn]; simp [kioAr, openOne, openTwo])
      (by simp [kioAr]) ((hdv _ _).trans dR) (fun a => ?_) (fun a v hv => ?_)
    · rw [hfn]; simp [kioG, openOne, openTwo]
    · rw [hso]
      have : g a rPlus = some v := by simpa [kioG] using hv
      exact ⟨ioInt, hg a rPlus v this⟩
  · obtain ⟨e, he, hsh⟩ := kio_any t2812
    obtain ⟨hfn, hp, hr⟩ := constDvB_spec hsh
    exact ⟨e, he, hfn, nod_const_dv_eqn hM hc hp hr (hfn ▸ nErr) (by rw [hfn]; simp [kioAr, stderrN, openOne, openTwo])
      (by rw [hfn]; exact gErr) ((hdv _ _).trans d2)⟩
  · obtain ⟨e, he, hsh⟩ := kio_any t2813
    obtain ⟨hfn, hp, hr⟩ := constDvB_spec hsh
    exact ⟨e, he, hfn, nod_const_dv_eqn hM hc hp hr (hfn ▸ nIn) (by rw [hfn]; exact aIn) (by rw [hfn]; exact gIn)
      ((hdv _ _).trans d0)⟩
  · obtain ⟨e, he, hsh⟩ := kio_any t2814
    obtain ⟨hfn, hp, hr⟩ := constDvB_spec hsh
    exact ⟨e, he, hfn, nod_const_dv_eqn hM hc hp hr (hfn ▸ nOut) (by rw [hfn]; exact aOut) (by rw [hfn]; exact gOut)
      ((hdv _ _).trans d1)⟩
  · exact ⟨_, t2614, nod_const_dv_functional hM nErr (by simp [kioAr, stderrN, openOne, openTwo]) gErr
      ((hdv _ _).trans d2)⟩
  · intro a b ha hb ρ m
    have := hM.names openTwo nTwo [a, b] (by simp [kioAr]) (by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ha
      · rw [List.mem_singleton.mp hw]; exact hb) ρ m
    have hGv : kioG g G0 openTwo [a, b] = g a b := by simp [kioG]
    rw [hGv] at this
    exact this
  · exact kil_fun H hM2 hN2t hgs (kil_total _ (by decide)).1 rfl (htot _ (by decide)) t2603
  · exact kil_fun H hM2 hN2t hgs (kil_total _ (by decide)).1 rfl (htot _ (by decide)) t2604
  · exact kil_fun H hM2 hN2t hgs (kil_total _ (by decide)).1 rfl (htot _ (by decide)) t2613
  · exact kil_fun H hM2 hN2t hgs (kil_total _ (by decide)).1 rfl (htot _ (by decide)) t2621
  · intro p hp ws hl hws ρ m
    have hfind := kil_self p hp
    have h := hM2.names p.1 (hN2t p hp) ws (by simp only [kilAr, hfind]; exact hl) hws ρ m
    have e : kilG gs (kioG g G0) p.1 ws = gs p.1 ws := by simp only [kilG, hfind]
    rw [e] at h
    exact h

/-- info: 'GenEqsNodirE2CellsStream.kio_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kio_instance

/-- The family that gives the `total` symbols the empty K and the others no value. -/
def kilGs : String → List GroundTerm → Option GroundTerm := fun n _ =>
  match kioTotal.find? (·.1 == n) with
  | some _ => some (.ctor dotk [])
  | none => none

theorem kilGs_facts : (∀ p ∈ kioHooked, (kioTotal.find? (·.1 == p.1)).isSome = true → p.2.2 = Srt.k) ∧
    ∀ p ∈ kioTotal, (kioTotal.find? (·.1 == p.1)).isSome = true := by decide +kernel

/-- A `g` into `IOInt` (the function with no value) and a family `gs` (`kilGs`) exist, so the
instance is not vacuous. -/
example (H : HookParams) := kio_instance H (fun _ _ => none) (fun _ _ _ h => by cases h) kilGs
  (fun p hp ws v h => by
    unfold kilGs at h
    cases hf : kioTotal.find? (·.1 == p.1) with
    | none => rw [hf] at h; cases h
    | some q =>
      rw [hf] at h
      cases h
      rw [kilGs_facts.1 p hp (by rw [hf]; rfl)]
      exact kil_srtK.2)
  (fun p hp ws => by
    unfold kilGs
    cases hf : kioTotal.find? (·.1 == p.1) with
    | none => have := kilGs_facts.2 p hp; rw [hf] at this; cases this
    | some q => exact ⟨_, rfl⟩)

end GenEqsNodirE2CellsStream
