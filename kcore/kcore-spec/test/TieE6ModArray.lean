/-
  The tie (C14) on `f2-examples/e6-mod-array.kompile.kore`, the kompiled text of construct fixture e6-mod-array
  (`test/constructs/fixtures/e6-mod-array`), sentence by sentence, against the translation of the text as
  written (`trS ad := trAxiom k.symbolDecls k.aliasNames ad`), on the literals `kore` and `defn`, for
  every interpretation H. Nothing here reads `Parse.parse` or `emit`. Originally written by
  `test/constructs/tiegen.py e6-mod-array`. Refresh the class and size literals with
  `lake env lean --run test/constructs/TieData.lean test/TieE6ModArray.lean`. Check from the package root: `lake env lean -j1 test/TieE6ModArray.lean`.

  Layer 1.
  - `wf_defn`: `wf defn = true`.
  - The account: the class lists partition the 269 sentences of the user module E6-MOD-ARRAY, in
    `tieClasses`' order (`account`, `account_sizes`, `account_classes`); the no-direction class holds
    exactly the sentences that apply a symbol Γ lacks (`account_absent`, `absent_closed`).
  - `absent_proj_below`: the 14 no-direction sentences that are equations of a projection
    `project:X` are of sorts X that are K, KItem or below KItem in Γ (`GenEqs.projBelowB`).
  - `attrs_agree`: the attributes the translation does not read agree with `defn`.
  - `sig_origin_but_next`: each item of `sigItems c` but one is a declaration's item
    of the text, a declared instance's arity, or a surplus item; the one is next's arity at the configuration sort, which Γ states
    and the text, having no `\rewrites` (`text_nextless`), does not. `decls_entailed`: Γ entails
    the item of each declaration without sort parameters of a symbol Γ has (by ranges of the lists).
  - The definition reads no confined sort (`readsConfined_c`), has no open generator (`noRaw`) and
    owes no fact (`term_named`, `total_named`, `agree_named`, `match_named`), so Γ with the step's
    closure has a model for every H (`consistent`).

  Layer 2, by class (indices are the text's axiom numbers, `AxiomDecl.index`).
  - Function equations (39): each of Γ's items is the translation of one sentence up to a renaming
    of element variables, free and bound, both ways, in the order `fnText` lists them (`fn_align`;
    `alphaB`, `satisfies_of_alphaB`): pattern for pattern but for the `[owise]` equation
    (`fn_shape_but_owise`), whose exclusion the text writes with its own bound variable
    (`owise_not_literal`). `fns_entailed` (E), `fns_from_text` (the converse), `fn_prios` (the
    priorities the sentences state are the clauses').
  - Constructor sentences (27): entailed by Γ (`cons_entailed`).
  - No junk (3 of a sort without generators, `nojunk_trivial_entailed`; 7 equal to
    one of Γ's constructor items, `nojunk_items`; 1 KItem's with its disjuncts in the text's
    order, `nojunk_kitem_entailed`).
  - Set idempotence (61): Γ with it has no model (`idem_refuted`).
  - Library sample, 163 (`I -Int 0 = I`): holds at values (`lib166`, `lib166_at_values`).
  - The converse over Γ's content: each premise is a function sentence's translation up to a
    renaming, one of the five parts Γ defines by predicates, or definedness (`gamma_origin`,
    `gamma_from`).
  - Function functional: at values in every model of `Γc`, from `FnHyp`, which holds for every H
    (`fnHypH`), and the sort predicates' results (`fnFun_at_values`, `fnFun_account`).
  - Hooked functional, collection law, library: at values (no theorem here); no direction:
    `absent_closed`.

  The sentences with no counterpart in f2-examples/ens.kompile.kore are `unmapped` (21);
  the sentences of a class with a theorem that no theorem here holds of are `uncovered` (0).
-/
import KcoreTests.TieSignatureNames
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.TieE6ModArray

open KCore ML Faithful KoreAML

kore_term kore from "f2-examples/e6-mod-array.kompile.kore"
definition_of defn from "f2-examples/e6-mod-array.kompile.kore"
user_axioms U from "f2-examples/e6-mod-array.kompile.kore" module "E6-MOD-ARRAY"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

/-- No parameter of the definition is an open generator. -/
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

/-- The definition reads no confined sort: its theory is Γ. -/
theorem readsConfined_c : c.readsConfined = false := by decide +kernel

/-- The axioms of the user module, in text order. -/
noncomputable def userAxioms : List AxiomDecl := kore.axiomDecls.filter (·.module == "E6-MOD-ARRAY")

theorem userAxioms_eq : userAxioms = U.all := by kernel_rfl
theorem userAxioms_length : U.all.length = 269 := by decide +kernel

/-- `tr s`: the item `Theory.ofDefinition kore` holds for the sentence. -/
noncomputable def trS (ad : AxiomDecl) : Item := trAxiom kore.symbolDecls kore.aliasNames ad

theorem trS_is_text : (Theory.ofDefinition kore).axioms = kore.axiomDecls.map trS := rfl

/-! ## Layer 1 -/

set_option maxHeartbeats 1000000 in
theorem coreOK : c.coreOK = true := by decide_cheap
theorem coreOKH (H : HookParams) : (cH H).coreOK = true := (Semantics.coreOK_withHooks c H).trans coreOK

set_option maxHeartbeats 1000000 in
theorem wf_defn : wf defn = true := by decide_cheap

/-! ## The account: every sentence of the user module is in exactly one class -/

/-- Per class of the tie (`tieClasses`), the indices (`AxiomDecl.index`) of its sentences. -/
def classes : List (String × List Nat) :=
  [("function equation", [177, 178, 179, 180, 195, 211, 212, 213, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228,
      229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246,
      247, 250, 271]),
   ("rewrite rule", []),
   ("priority equation", []),
   ("constructor functional", [22, 24, 26, 28, 79, 103, 104]),
   ("subsort", [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]),
   ("injectivity", [23, 25, 27, 29, 80]),
   ("distinctness", []),
   ("no junk", [113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123]),
   ("function functional", [69, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98]),
   ("hooked functional", [19, 20, 21, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
      56, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 77, 78, 81, 83, 100, 101, 102, 105, 106, 107,
      108, 109, 110]),
   ("collection law", [53, 54, 55, 57, 58, 59, 60, 62, 63]),
   ("library", [129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147,
      148, 149, 150, 151, 152, 153, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167,
      168, 169, 170, 171, 172, 173, 174, 175, 176, 181, 182, 183, 184, 185, 186, 187, 188, 189, 191,
      192, 193, 194, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 214,
      248, 249, 251, 252, 253, 254, 269, 270]),
   ("set idempotence", [61]),
   ("set-variable lemma", [124, 125, 126, 127, 128, 272]),
   ("function law", []),
   ("open generator law", []),
   ("open generator functional", []),
   ("parameter functional", []),
   ("parameter lemma", []),
   ("user lemma", []),
   ("user lemma at values", []),
   ("no direction", [36, 40, 42, 74, 76, 82, 99, 111, 112, 154, 190, 215, 216, 217, 218, 255, 256, 257, 258,
      259, 260, 261, 262, 263, 264, 265, 266, 267, 268])]

/-- The indices of a class. -/
def classOf (n : String) : List Nat := (classes.filter (·.1 == n)).flatMap (·.2)

/-- The indices of the user module's sentences, in text order, are 4, …, 272. -/
theorem indices_eq : U.all.map (·.index) = List.range' 4 269 := by decide +kernel

/-- The class lists, sorted (10 passes of `KoreAML.Distinct.msort`), are the same range. -/
theorem classes_sorted : KoreAML.Distinct.msort 10 (classes.flatMap (·.2)) = List.range' 4 269 := by
  decide +kernel

/-- **The account**: the class lists partition the user module's sentences. Their concatenation is
a permutation of the sentences' indices, which are distinct, so each sentence is in one class and
in it once: sorted, the class lists are the range the indices are (`tacAccount_of_msort`). -/
theorem account : (classes.flatMap (·.2)).isPerm (userAxioms.map (·.index)) = true ∧
    (userAxioms.map (·.index)).Nodup :=
  tacAccount_of_msort classes_sorted (by rw [userAxioms_eq]; exact indices_eq)

/-- The class sizes. -/
theorem account_sizes : classes.map (fun cl => (cl.1, cl.2.length)) =
    [("function equation", 39), ("rewrite rule", 0), ("priority equation", 0), ("constructor functional", 7), ("subsort", 15), ("injectivity", 5), ("distinctness", 0), ("no junk", 11), ("function functional", 16), ("hooked functional", 47), ("collection law", 9), ("library", 84), ("set idempotence", 1), ("set-variable lemma", 6), ("function law", 0), ("open generator law", 0), ("open generator functional", 0), ("parameter functional", 0), ("parameter lemma", 0), ("user lemma", 0), ("user lemma at values", 0), ("no direction", 29)] := by
  decide +kernel

/-- The classes are the tie's (`tieClasses`, which gives each its direction), in its order. -/
theorem account_classes : classes.map (·.1) = tieClasses.map (·.1) := by decide +kernel

/-- The sentence is in the no-direction class exactly where it applies a head Γ lacks. -/
noncomputable def absentP (ad : AxiomDecl) : Bool :=
  (classOf "no direction").contains ad.index != (appHeadsOf ad.ax.pattern).all (gammaHasHead c)

/-- The heads at which Γ applies its symbols (`gammaHeads c`), written out. -/
def gHeads : List (String × List Kore.KSort) :=
  [("kseq", []), ("dotk", []), ("Lbl'-LT-'generatedTop'-GT-'", []),
   ("Lbl'-LT-'generatedTop'-GT-'-fragment", []), ("Lbl'-LT-'k'-GT-'", []), ("LblnoKCell", []),
   ("Lbl'-LT-'generatedCounter'-GT-'", []), ("LblnoGeneratedCounterCell", []),
   ("Lblarr'LParUndsCommUndsCommUndsRParUnds'ARRAY-IN-K'Unds'Array'Unds'List'Unds'Int'Unds'KItem", []),
   ("Lbl'UndsLSqBUnds-LT-'-'UndsRSqB'", []),
   ("Lbl'UndsLSqBUnds-LT-'-undef'RSqBUnds'ARRAY-SYNTAX'Unds'Array'Unds'Array'Unds'Int", []),
   ("Lbl'UndsLSqBUndsRSqBUnds'ARRAY-SYNTAX'Unds'KItem'Unds'Array'Unds'Int", []),
   ("Lbl'Unds'in'Unds'keys'LParUndsRParUnds'ARRAY-SYNTAX'Unds'Bool'Unds'Int'Unds'Array", []),
   ("LblensureOffsetList'LParUndsCommUndsCommUndsRParUnds'ARRAY-IN-K'Unds'List'Unds'List'Unds'Int'Unds'KItem", []),
   ("LblfillArray'LParUndsCommUndsCommUndsCommUndsRParUnds'ARRAY-SYNTAX'Unds'Array'Unds'Array'Unds'Int'Unds'Int'Unds'KItem", []),
   ("LblmakeArray'LParUndsCommUndsRParUnds'ARRAY-IN-K'Unds'Array'Unds'Int'Unds'KItem", []),
   ("LblupdateArray'LParUndsCommUndsCommUndsRParUnds'ARRAY-SYNTAX'Unds'Array'Unds'Array'Unds'Int'Unds'List", []),
   ("LblisK", []), ("LblisKItem", []), ("LblisKConfigVar", []), ("LblisMap", []), ("LblisSet", []),
   ("LblisList", []), ("LblisBool", []), ("LblisInt", []), ("LblisGeneratedTopCell", []),
   ("LblisGeneratedTopCellFragment", []), ("LblisKCell", []), ("LblisKCellOpt", []),
   ("LblisGeneratedCounterCell", []), ("LblisGeneratedCounterCellOpt", []), ("LblisArray", []),
   ("Lblite", [.ctor ⟨⟨"SortK"⟩⟩ []]), ("LblnotBool'Unds'", []), ("Lbl'Unds'andBool'Unds'", []),
   ("Lbl'Unds'andThenBool'Unds'", []), ("Lbl'Unds'orBool'Unds'", []),
   ("Lbl'Unds'orElseBool'Unds'", []), ("Lbl'Unds'xorBool'Unds'", []),
   ("Lbl'Unds'impliesBool'Unds'", []), ("Lbl'UndsEqlsEqls'Bool'Unds'", []),
   ("Lbl'UndsEqlsSlshEqls'Bool'Unds'", []), ("Lbl'UndsPlus'Int'Unds'", []),
   ("Lbl'Unds'-Int'Unds'", []), ("Lbl'UndsStar'Int'Unds'", []), ("Lbl'UndsSlsh'Int'Unds'", []),
   ("Lbl'UndsPerc'Int'Unds'", []), ("Lbl'Unds'divInt'Unds'", []), ("Lbl'Unds'modInt'Unds'", []),
   ("LblminInt'LParUndsCommUndsRParUnds'INT-COMMON'Unds'Int'Unds'Int'Unds'Int", []),
   ("LblmaxInt'LParUndsCommUndsRParUnds'INT-COMMON'Unds'Int'Unds'Int'Unds'Int", []),
   ("Lbl'Unds-LT-'Int'Unds'", []), ("Lbl'Unds-LT-Eqls'Int'Unds'", []),
   ("Lbl'Unds-GT-'Int'Unds'", []), ("Lbl'Unds-GT-Eqls'Int'Unds'", []),
   ("Lbl'UndsEqlsEqls'Int'Unds'", []), ("Lbl'UndsEqlsSlshEqls'Int'Unds'", []),
   ("LblabsInt'LParUndsRParUnds'INT-COMMON'Unds'Int'Unds'Int", []),
   ("LblfreshInt'LParUndsRParUnds'INT'Unds'Int'Unds'Int", []), ("Lbl'Unds-GT--GT-'Int'Unds'", []),
   ("Lbl'Unds-LT--LT-'Int'Unds'", []),
   ("Lbllog2Int'LParUndsRParUnds'INT-COMMON'Unds'Int'Unds'Int", []),
   ("Lbl'UndsXor-Perc'Int'UndsUnds'", []),
   ("LblbitRangeInt'LParUndsCommUndsCommUndsRParUnds'INT-COMMON'Unds'Int'Unds'Int'Unds'Int'Unds'Int", []),
   ("LblsignExtendBitRangeInt'LParUndsCommUndsCommUndsRParUnds'INT-COMMON'Unds'Int'Unds'Int'Unds'Int'Unds'Int", []),
   ("Lbl'UndsXor-'Int'Unds'", []), ("Lbl'UndsEqlsEqls'K'Unds'", []),
   ("Lbl'UndsEqlsSlshEqls'K'Unds'", []), ("Lbl'Stop'Map", []), ("Lbl'UndsPipe'-'-GT-Unds'", []),
   ("Lbl'Unds'Map'Unds'", []), ("LblMap'Coln'update", []), ("Lbl'UndsLSqBUnds-LT-'-undef'RSqB'", []),
   ("LblMap'Coln'lookup", []), ("LblMap'Coln'lookupOrDefault", []),
   ("Lbl'Unds'in'Unds'keys'LParUndsRParUnds'MAP'Unds'Bool'Unds'KItem'Unds'Map", []),
   ("LblsizeMap", []), ("LblremoveAll'LParUndsCommUndsRParUnds'MAP'Unds'Map'Unds'Map'Unds'Set", []),
   ("Lblkeys'LParUndsRParUnds'MAP'Unds'Set'Unds'Map", []), ("Lbl'Stop'Set", []), ("LblSetItem", []),
   ("Lbl'Unds'Set'Unds'", []), ("Lbl'UndsPipe'Set'UndsUnds'SET'Unds'Set'Unds'Set'Unds'Set", []),
   ("LblintersectSet'LParUndsCommUndsRParUnds'SET'Unds'Set'Unds'Set'Unds'Set", []),
   ("LblSet'Coln'difference", []), ("LblSet'Coln'in", []),
   ("Lbl'Unds-LT-Eqls'Set'UndsUnds'SET'Unds'Bool'Unds'Set'Unds'Set", []),
   ("Lblsize'LParUndsRParUnds'SET'Unds'Int'Unds'Set", []), ("Lbl'Unds'List'Unds'", []),
   ("Lbl'Stop'List", []), ("LblListItem", []), ("LblpushList", []), ("LblList'Coln'get", []),
   ("LblList'Coln'range", []), ("Lbl'Unds'inList'Unds'", []), ("LblsizeList", []),
   ("LblList'Coln'set", []),
   ("LblmakeList'LParUndsCommUndsRParUnds'LIST'Unds'List'Unds'Int'Unds'KItem", []),
   ("LblupdateList'LParUndsCommUndsCommUndsRParUnds'LIST'Unds'List'Unds'List'Unds'Int'Unds'List", []),
   ("LblfillList'LParUndsCommUndsCommUndsCommUndsRParUnds'LIST'Unds'List'Unds'List'Unds'Int'Unds'Int'Unds'KItem", []),
   ("Lbl'UndsPlus'Float'UndsUnds'FLOAT'Unds'Float'Unds'Float'Unds'Float", []),
   ("Lbl'Unds'-Float'UndsUnds'FLOAT'Unds'Float'Unds'Float'Unds'Float", []),
   ("Lbl'UndsStar'Float'UndsUnds'FLOAT'Unds'Float'Unds'Float'Unds'Float", []),
   ("Lbl'UndsSlsh'Float'UndsUnds'FLOAT'Unds'Float'Unds'Float'Unds'Float", []),
   ("Lbl'UndsPerc'Float'UndsUnds'FLOAT'Unds'Float'Unds'Float'Unds'Float", []),
   ("Lbl--Float'UndsUnds'FLOAT'Unds'Float'Unds'Float", []),
   ("LblabsFloat'LParUndsRParUnds'FLOAT'Unds'Float'Unds'Float", []),
   ("LblfloorFloat'LParUndsRParUnds'FLOAT'Unds'Float'Unds'Float", []),
   ("LblceilFloat'LParUndsRParUnds'FLOAT'Unds'Float'Unds'Float", []),
   ("LbltruncFloat'LParUndsRParUnds'FLOAT'Unds'Float'Unds'Float", []),
   ("LblsqrtFloat'LParUndsRParUnds'FLOAT'Unds'Float'Unds'Float", []),
   ("Lbl'Unds-LT-Eqls'Float'UndsUnds'FLOAT'Unds'Bool'Unds'Float'Unds'Float", []),
   ("Lbl'Unds-LT-'Float'UndsUnds'FLOAT'Unds'Bool'Unds'Float'Unds'Float", []),
   ("Lbl'Unds-GT-Eqls'Float'UndsUnds'FLOAT'Unds'Bool'Unds'Float'Unds'Float", []),
   ("Lbl'Unds-GT-'Float'UndsUnds'FLOAT'Unds'Bool'Unds'Float'Unds'Float", []),
   ("Lbl'UndsEqlsEqls'Float'Unds'", []),
   ("Lbl'UndsEqlsSlshEqls'Float'UndsUnds'FLOAT'Unds'Bool'Unds'Float'Unds'Float", []),
   ("LblisNaN'LParUndsRParUnds'FLOAT'Unds'Bool'Unds'Float", []),
   ("LblisInfinite'LParUndsRParUnds'FLOAT'Unds'Bool'Unds'Float", []),
   ("LblprecisionFloat'LParUndsRParUnds'FLOAT'Unds'Int'Unds'Float", []),
   ("LblexponentBitsFloat'LParUndsRParUnds'FLOAT'Unds'Int'Unds'Float", []),
   ("LblroundFloat'LParUndsCommUndsCommUndsRParUnds'FLOAT'Unds'Float'Unds'Float'Unds'Int'Unds'Int", []),
   ("LblInt2Float'LParUndsCommUndsCommUndsRParUnds'FLOAT'Unds'Float'Unds'Int'Unds'Int'Unds'Int", []),
   ("LblmaxValueFloat'LParUndsCommUndsRParUnds'FLOAT'Unds'Float'Unds'Int'Unds'Int", []),
   ("LblminValueFloat'LParUndsCommUndsRParUnds'FLOAT'Unds'Float'Unds'Int'Unds'Int", []),
   ("Lbl'UndsPlus'String'UndsUnds'STRING-COMMON'Unds'String'Unds'String'Unds'String", []),
   ("LbllengthString'LParUndsRParUnds'STRING-COMMON'Unds'Int'Unds'String", []),
   ("LblordChar'LParUndsRParUnds'STRING-COMMON'Unds'Int'Unds'String", []),
   ("LblsubstrString'LParUndsCommUndsCommUndsRParUnds'STRING-COMMON'Unds'String'Unds'String'Unds'Int'Unds'Int", []),
   ("LblfindString'LParUndsCommUndsCommUndsRParUnds'STRING-COMMON'Unds'Int'Unds'String'Unds'String'Unds'Int", []),
   ("LblrfindString'LParUndsCommUndsCommUndsRParUnds'STRING-COMMON'Unds'Int'Unds'String'Unds'String'Unds'Int", []),
   ("LblfindChar'LParUndsCommUndsCommUndsRParUnds'STRING-COMMON'Unds'Int'Unds'String'Unds'String'Unds'Int", []),
   ("LblrfindChar'LParUndsCommUndsCommUndsRParUnds'STRING-COMMON'Unds'Int'Unds'String'Unds'String'Unds'Int", []),
   ("LblString2Bool'LParUndsRParUnds'STRING-COMMON'Unds'Bool'Unds'String", []),
   ("LblString2Int'LParUndsRParUnds'STRING-COMMON'Unds'Int'Unds'String", []),
   ("LblString2Base'LParUndsCommUndsRParUnds'STRING-COMMON'Unds'Int'Unds'String'Unds'Int", []),
   ("Lblreplace'LParUndsCommUndsCommUndsCommUndsRParUnds'STRING-COMMON'Unds'String'Unds'String'Unds'String'Unds'String'Unds'Int", []),
   ("LblreplaceFirst'LParUndsCommUndsCommUndsRParUnds'STRING-COMMON'Unds'String'Unds'String'Unds'String'Unds'String", []),
   ("LblcountAllOccurrences'LParUndsCommUndsRParUnds'STRING-COMMON'Unds'Int'Unds'String'Unds'String", []),
   ("LblreplaceAll'LParUndsCommUndsCommUndsRParUnds'STRING-COMMON'Unds'String'Unds'String'Unds'String'Unds'String", []),
   ("Lbl'UndsEqlsEqls'String'UndsUnds'STRING-COMMON'Unds'Bool'Unds'String'Unds'String", []),
   ("Lbl'UndsEqlsSlshEqls'String'UndsUnds'STRING-COMMON'Unds'Bool'Unds'String'Unds'String", []),
   ("Lbl'Unds-LT-'String'UndsUnds'STRING-COMMON'Unds'Bool'Unds'String'Unds'String", []),
   ("Lbl'Unds-LT-Eqls'String'UndsUnds'STRING-COMMON'Unds'Bool'Unds'String'Unds'String", []),
   ("Lbl'Unds-GT-'String'UndsUnds'STRING-COMMON'Unds'Bool'Unds'String'Unds'String", []),
   ("Lbl'Unds-GT-Eqls'String'UndsUnds'STRING-COMMON'Unds'Bool'Unds'String'Unds'String", []),
   ("LblchrChar'LParUndsRParUnds'STRING-COMMON'Unds'String'Unds'Int", []),
   ("LblInt2String'LParUndsRParUnds'STRING-COMMON'Unds'String'Unds'Int", []),
   ("LblBool2String'LParUndsRParUnds'STRING-COMMON'Unds'String'Unds'Bool", []),
   ("LblBase2String'LParUndsCommUndsRParUnds'STRING-COMMON'Unds'String'Unds'Int'Unds'Int", []),
   ("LblBytes2Int'LParUndsCommUndsCommUndsRParUnds'BYTES-HOOKED'Unds'Int'Unds'Bytes'Unds'Endianness'Unds'Signedness", []),
   ("Lbl'UndsLSqBUnds-LT-'-'UndsRSqBUnds'BYTES-HOOKED'Unds'Bytes'Unds'Bytes'Unds'Int'Unds'Int", []),
   ("Lbl'UndsLSqBUndsRSqBUnds'BYTES-HOOKED'Unds'Int'Unds'Bytes'Unds'Int", []),
   ("LblsubstrBytes'LParUndsCommUndsCommUndsRParUnds'BYTES-HOOKED'Unds'Bytes'Unds'Bytes'Unds'Int'Unds'Int", []),
   ("LblreplaceAtBytes'LParUndsCommUndsCommUndsRParUnds'BYTES-HOOKED'Unds'Bytes'Unds'Bytes'Unds'Int'Unds'Bytes", []),
   ("LblmemsetBytes'LParUndsCommUndsCommUndsCommUndsRParUnds'BYTES-HOOKED'Unds'Bytes'Unds'Bytes'Unds'Int'Unds'Int'Unds'Int", []),
   ("LblpadRightBytes'LParUndsCommUndsCommUndsRParUnds'BYTES-HOOKED'Unds'Bytes'Unds'Bytes'Unds'Int'Unds'Int", []),
   ("LblpadLeftBytes'LParUndsCommUndsCommUndsRParUnds'BYTES-HOOKED'Unds'Bytes'Unds'Bytes'Unds'Int'Unds'Int", []),
   ("LblreverseBytes'LParUndsRParUnds'BYTES-HOOKED'Unds'Bytes'Unds'Bytes", []),
   ("LbllengthBytes'LParUndsRParUnds'BYTES-HOOKED'Unds'Int'Unds'Bytes", []),
   ("Lbl'UndsPlus'Bytes'UndsUnds'BYTES-HOOKED'Unds'Bytes'Unds'Bytes'Unds'Bytes", []),
   ("Lbl'Stop'Bytes'Unds'BYTES-HOOKED'Unds'Bytes", []),
   ("LblInt2Bytes'LParUndsCommUndsCommUndsRParUnds'BYTES-HOOKED'Unds'Bytes'Unds'Int'Unds'Int'Unds'Endianness", []),
   ("Lbl'Stop'RangeMap", []), ("Lbl'Unds'r'Pipe'-'-GT-Unds'", []), ("Lbl'Unds'RangeMap'Unds'", []),
   ("LblRangeMap'Coln'lookup", []), ("LblRangeMap'Coln'lookupOrDefault", []),
   ("LblRangeMap'Coln'find'Unds'range", []), ("LblRangeMap'Coln'update", []),
   ("Lbl'Unds'r'LSqBUnds-LT-'-undef'RSqB'", []),
   ("Lbl'Unds'-RangeMap'UndsUnds'RANGEMAP'Unds'RangeMap'Unds'RangeMap'Unds'RangeMap", []),
   ("LblupdateRangeMap'LParUndsCommUndsRParUnds'RANGEMAP'Unds'RangeMap'Unds'RangeMap'Unds'RangeMap", []),
   ("LblremoveAll'LParUndsCommUndsRParUnds'RANGEMAP'Unds'RangeMap'Unds'RangeMap'Unds'Set", []),
   ("Lbl'Unds'in'Unds'keys'LParUndsRParUnds'RANGEMAP'Unds'Bool'Unds'KItem'Unds'RangeMap", []),
   ("LblsizeRangeMap", []),
   ("Lbl'Unds-LT-Eqls'RangeMap'UndsUnds'RANGEMAP'Unds'Bool'Unds'RangeMap'Unds'RangeMap", []),
   ("Lblkeys'LParUndsRParUnds'RANGEMAP'Unds'Set'Unds'RangeMap", []),
   ("inj", [.ctor ⟨⟨"SortKCell"⟩⟩ [], .ctor ⟨⟨"SortKCellOpt"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortGeneratedCounterCell"⟩⟩ [], .ctor ⟨⟨"SortGeneratedCounterCellOpt"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortKConfigVar"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortMap"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortSet"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortList"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortBool"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortInt"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortGeneratedTopCell"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortGeneratedTopCellFragment"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortKCell"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortKCellOpt"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortGeneratedCounterCell"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortGeneratedCounterCellOpt"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []]),
   ("inj", [.ctor ⟨⟨"SortArray"⟩⟩ [], .ctor ⟨⟨"SortKItem"⟩⟩ []])]

/-- Γ's heads against the literal, 40 at a time, each range its own decision (one decision over all of them exceeds 12 GiB). -/
theorem gHeads_eq_0 : ((gammaHeads c).drop 0).take 40 = (gHeads.drop 0).take 40 := by decide +kernel
theorem gHeads_eq_40 : ((gammaHeads c).drop 40).take 40 = (gHeads.drop 40).take 40 := by decide +kernel
theorem gHeads_eq_80 : ((gammaHeads c).drop 80).take 40 = (gHeads.drop 80).take 40 := by decide +kernel
theorem gHeads_eq_120 : ((gammaHeads c).drop 120).take 40 = (gHeads.drop 120).take 40 := by decide +kernel
theorem gHeads_eq_160 : (gammaHeads c).drop 160 = gHeads.drop 160 := by decide +kernel

/-- The literal is Γ's heads. -/
theorem gHeads_eq : gammaHeads c = gHeads := tieEq_range gHeads_eq_0 (tieEq_range gHeads_eq_40 (tieEq_range gHeads_eq_80 (tieEq_range gHeads_eq_120 (gHeads_eq_160))))

/-- `absentP` with Γ's heads read from the literal `gHeads`. -/
noncomputable def absentPL (ad : AxiomDecl) : Bool :=
  (classOf "no direction").contains ad.index !=
    (appHeadsOf ad.ax.pattern).all (fun h => gHeads.any fun g => decide (g = h))

/-- `absentPL` is `absentP`: `gammaHasHead c` is membership in `gammaHeads c`, which is `gHeads`. -/
theorem absentPL_eq : absentPL = absentP := by
  funext ad; unfold absentPL absentP gammaHasHead; rw [gHeads_eq]

theorem absentE_0 : (((U.all).drop 0).take 40).all absentPL = true := by decide +kernel
theorem absentE_40 : (((U.all).drop 40).take 40).all absentPL = true := by decide +kernel
theorem absentE_80 : (((U.all).drop 80).take 40).all absentPL = true := by decide +kernel
theorem absentE_120 : (((U.all).drop 120).take 40).all absentPL = true := by decide +kernel
theorem absentE_160 : (((U.all).drop 160).take 40).all absentPL = true := by decide +kernel
theorem absentE_200 : (((U.all).drop 200).take 40).all absentPL = true := by decide +kernel
theorem absentE_240 : ((U.all).drop 240).all absentPL = true := by decide +kernel

/-- **A sentence outside the no-direction class applies only symbols Γ has**, each a head with its
sort arguments (`appHeadsOf`) among Γ's (`gammaHeads`), and each sentence of that class applies one
Γ lacks. -/
theorem account_absent : userAxioms.all (fun ad =>
    (classOf "no direction").contains ad.index != (appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true := by
  rw [userAxioms_eq]
  have h : (U.all).all absentPL = true :=
    tieAll_whole (l := U.all) (p := absentPL) <|
      tieAll_range (l := U.all) (p := absentPL) (a := 0) (n := 40) absentE_0 <|
      tieAll_range (l := U.all) (p := absentPL) (a := 40) (n := 40) absentE_40 <|
      tieAll_range (l := U.all) (p := absentPL) (a := 80) (n := 40) absentE_80 <|
      tieAll_range (l := U.all) (p := absentPL) (a := 120) (n := 40) absentE_120 <|
      tieAll_range (l := U.all) (p := absentPL) (a := 160) (n := 40) absentE_160 <|
      tieAll_range (l := U.all) (p := absentPL) (a := 200) (n := 40) absentE_200 <|
      absentE_240
  rw [absentPL_eq] at h; exact h

/-- **The no-direction class is closed**: every sentence outside it applies only symbols Γ has,
so no sentence with a direction applies a symbol Γ lacks. The injection `inj` is no member of
`kernelSyms` and is Γ's all the same at each subsort pair, where the constructor items state it
(`gammaHeads`). -/
theorem absent_closed :
    (userAxioms.filter (fun ad => !(classOf "no direction").contains ad.index)).all
      (fun ad => (appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true :=
  tieAbsent_of_account userAxioms _ _ account_absent

/-- The sentences of the no-direction class that are equations of a projection `project:X` (their
left side applies `Lblproject'Coln'X`), each with X. -/
def absentProj : List (Nat × String) :=
  [(255, "Array"), (256, "Bool"), (257, "GeneratedCounterCell"), (258, "GeneratedCounterCellOpt"),
   (259, "GeneratedTopCell"), (260, "GeneratedTopCellFragment"), (261, "Int"), (262, "K"),
   (263, "KCell"), (264, "KCellOpt"), (265, "KItem"), (266, "List"), (267, "Map"), (268, "Set")]

/-- Each sort of `absentProj` is K, KItem or a sort below KItem of Γ, with K and KItem
constructor sorts. -/
theorem absent_proj_below_c : absentProj.all (fun p => GenEqs.projBelowB c p.2) = true := by
  decide +kernel

/-- **The projections the no-direction class defines are of sorts below KItem**: `absentProj` is
the list of the no-direction sentences whose left side applies a symbol `Lblproject'Coln'X`, each
with that X, and each such X is K, KItem or a sort below KItem of Γ, with K and KItem constructor
sorts (`GenEqs.projBelowB`). So the pattern each of these equations is at is functional and
injective on X in every model of Γ (`GenEqs.projSel_fun`, `GenEqs.projSel_inj`): what the
equation states of the pattern's symbols, Γ entails. -/
theorem absent_proj_below (H : HookParams) :
    (userAxioms.filter (fun ad => (classOf "no direction").contains ad.index &&
        ((AttrsAgree.eqnHead ad.ax.pattern).getD "").startsWith "Lblproject'Coln'")).map
      (fun ad => (ad.index, AttrsAgree.eqnHead ad.ax.pattern)) =
      absentProj.map (fun p => (p.1, some ("Lblproject'Coln'" ++ p.2))) ∧
    absentProj.all (fun p => GenEqs.projBelowB (cH H) p.2) = true :=
  ⟨by rw [userAxioms_eq]; decide +kernel, absent_proj_below_c⟩

/-- The sentences whose text is none of f2-examples/ens.kompile.kore's user module, with their class. -/
def unmapped : List (Nat × String) :=
  [(14, "subsort"), (69, "function functional"), (79, "constructor functional"),
   (80, "injectivity"), (84, "function functional"), (113, "no junk"), (123, "no junk"),
   (177, "function equation"), (178, "function equation"), (179, "function equation"),
   (180, "function equation"), (195, "function equation"), (211, "function equation"),
   (212, "function equation"), (213, "function equation"), (218, "no direction"),
   (219, "function equation"), (220, "function equation"), (250, "function equation"),
   (255, "no direction"), (271, "function equation")]

/-- The sentences of a class with a theorem in the tie that no theorem of this file holds of: the
tie's remainder on this text. -/
def uncovered : List (Nat × String) :=
  []

/-- Each listed sentence is in its class in the account. -/
theorem lists_in_account : (unmapped ++ uncovered).all (fun ic => (classOf ic.2).contains ic.1) = true := by
  decide +kernel

/-! ## The attributes -/

/-- **The attributes of the text agree with `defn`** (`attrsAgree`): constructors, functions,
hooks, collection symbols, priorities. -/
theorem attrs_agree : attrsAgree kore defn = true := by decide +kernel

/-! ## The declarations: `sig_origin` and `decls_entailed`, by ranges -/

/-- `p` holds from `a` on where it holds on the `n` members from `a` and from `a + n` on. -/
theorem tieAllE_range {α : Type} {l : List α} {p : α → Bool} {a n : Nat}
    (h : ((l.drop a).take n).all p = true) (ht : (l.drop (a + n)).all p = true) :
    (l.drop a).all p = true := by
  rw [← List.take_append_drop n (l.drop a), List.all_append, h, List.drop_drop, ht]; rfl

/-- `p` holds of the whole list where it holds from `0` on. -/
theorem tieAllE_whole {α : Type} {l : List α} {p : α → Bool} (h : (l.drop 0).all p = true) :
    l.all p = true := h

/-- A declaration of the text, a surplus item, or the arity of a declared instance. -/
noncomputable def sigFrom (it : Item) : Bool :=
  (Theory.ofDefinition kore).signature.any (·.pat == it.pat) || surplusItem kore it || KoreAML.instItem kore it

/-- The text's signature entails the arity at the instance sort. -/
theorem sig_instance_entailed (it : Item) (h : KoreAML.instItem kore it = true) :
    itemsPremises (Theory.ofDefinition kore).signature ⊧ it.pat := KoreAML.instItem_sound h

/-- Next's arity at the configuration sort, which Γ states whatever the text. -/
noncomputable def nextItem : Item := KoreAML.nextArityItem [] (srtOf c topCellSort)

/-- No sentence of the text has a `\rewrites` or a `\next`, so the text's signature states the
arity of next at no sort. -/
theorem text_nextless : kore.axiomDecls.all (fun ad => (nextSortsOf ad.ax.pattern).isEmpty) = true := by
  decide +kernel

/-- The item has an origin in the text, or is next's arity at the configuration sort. -/
noncomputable def sigFromN (it : Item) : Bool := sigFrom it || it.pat == nextItem.pat

-- Check the reader's spellings once for every surplus-item comparison.
tie_signature_names names for kore from "f2-examples/e6-mod-array.kompile.kore"

local macro "decide_sig" : tactic =>
  `(tactic| (
    delta sigFromN sigFrom
    simp only [surplusItem, Parse.Names.sortNameOf, names.sorts_eq, names.syms_eq]
    decide +kernel))

theorem sigE_0 : (((sigItems c).drop 0).take 34).all sigFromN = true := by decide_sig
theorem sigE_34 : (((sigItems c).drop 34).take 13).all sigFromN = true := by decide_sig
theorem sigE_47 : (((sigItems c).drop 47).take 13).all sigFromN = true := by decide_sig
theorem sigE_60 : (((sigItems c).drop 60).take 13).all sigFromN = true := by decide_sig
theorem sigE_73 : (((sigItems c).drop 73).take 13).all sigFromN = true := by decide_sig
theorem sigE_86 : (((sigItems c).drop 86).take 13).all sigFromN = true := by decide_sig
theorem sigE_99 : (((sigItems c).drop 99).take 13).all sigFromN = true := by decide_sig
theorem sigE_112 : (((sigItems c).drop 112).take 13).all sigFromN = true := by decide_sig
theorem sigE_125 : (((sigItems c).drop 125).take 13).all sigFromN = true := by decide_sig
theorem sigE_138 : (((sigItems c).drop 138).take 13).all sigFromN = true := by decide_sig
theorem sigE_151 : (((sigItems c).drop 151).take 13).all sigFromN = true := by decide_sig
theorem sigE_164 : (((sigItems c).drop 164).take 13).all sigFromN = true := by decide_sig
theorem sigE_177 : (((sigItems c).drop 177).take 13).all sigFromN = true := by decide_sig
theorem sigE_190 : (((sigItems c).drop 190).take 13).all sigFromN = true := by decide_sig
theorem sigE_203 : ((sigItems c).drop 203).all sigFromN = true := by decide_sig

theorem sig_sizes : (sigItems c).length = 215 := by decide +kernel

/-- **Every item of Γ's signature but next's arity has its origin**: the item of a declaration of
the text, an arity entailed by a parametric declaration, or the sort constant of a registry sort
or the arity of an interpreted hooked symbol that
the text does not declare at that shape. Next's arity at the configuration sort has none: the
text has no rule (`text_nextless`). -/
theorem sig_origin_but_next : (sigItems c).all (fun it =>
    (Theory.ofDefinition kore).signature.any (·.pat == it.pat) || surplusItem kore it ||
      KoreAML.instItem kore it || it.pat == nextItem.pat) = true :=
  tieAllE_whole (p := sigFromN) <|
    tieAllE_range (a := 0) (n := 34) sigE_0 <|
    tieAllE_range (a := 34) (n := 13) sigE_34 <|
    tieAllE_range (a := 47) (n := 13) sigE_47 <|
    tieAllE_range (a := 60) (n := 13) sigE_60 <|
    tieAllE_range (a := 73) (n := 13) sigE_73 <|
    tieAllE_range (a := 86) (n := 13) sigE_86 <|
    tieAllE_range (a := 99) (n := 13) sigE_99 <|
    tieAllE_range (a := 112) (n := 13) sigE_112 <|
    tieAllE_range (a := 125) (n := 13) sigE_125 <|
    tieAllE_range (a := 138) (n := 13) sigE_138 <|
    tieAllE_range (a := 151) (n := 13) sigE_151 <|
    tieAllE_range (a := 164) (n := 13) sigE_164 <|
    tieAllE_range (a := 177) (n := 13) sigE_177 <|
    tieAllE_range (a := 190) (n := 13) sigE_190 <|
    sigE_203

kernel_rfl sigItems_withHooks : ∀ (c : Semantics) (H : HookParams), sigItems (c.withHooks H) = sigItems c

/-- Γ has a symbol under the name `n`. -/
noncomputable def hasSym (n : String) : Bool := (kernelSyms c).any fun k => c.symName k.name == n

noncomputable def plainSorts : List SortDecl := kore.sortDecls.filter (·.params.isEmpty)
noncomputable def plainSyms : List SymbolDecl := kore.symbolDecls.filter fun sd => sd.params.isEmpty && hasSym sd.name
noncomputable def declItems : List Item := plainSorts.map sortConstantItem ++ plainSyms.map arityItem

/-- The item is one of `sigItems c`, pattern for pattern. -/
noncomputable def inSigItems (it : Item) : Bool := (sigItems c).any (·.pat == it.pat)

/-- The declarations of the text: sorts, sorts without parameters, symbols, symbols without
parameters that Γ has, symbols with parameters, symbols without parameters that Γ lacks. -/
theorem decl_counts :
    (kore.sortDecls.length, plainSorts.length, kore.symbolDecls.length, plainSyms.length,
      (kore.symbolDecls.filter fun sd => !sd.params.isEmpty).length,
      (kore.symbolDecls.filter fun sd => sd.params.isEmpty && !hasSym sd.name).length) = (16, 15, 137, 99, 5, 33) := by
  decide +kernel

theorem declsE_0 : (((declItems).drop 0).take 25).all inSigItems = true := by decide +kernel
theorem declsE_25 : (((declItems).drop 25).take 25).all inSigItems = true := by decide +kernel
theorem declsE_50 : (((declItems).drop 50).take 25).all inSigItems = true := by decide +kernel
theorem declsE_75 : (((declItems).drop 75).take 25).all inSigItems = true := by decide +kernel
theorem declsE_100 : ((declItems).drop 100).all inSigItems = true := by decide +kernel

theorem decls_in_sig : declItems.all inSigItems = true :=
  tieAllE_whole (p := inSigItems) <|
    tieAllE_range (a := 0) (n := 25) declsE_0 <|
    tieAllE_range (a := 25) (n := 25) declsE_25 <|
    tieAllE_range (a := 50) (n := 25) declsE_50 <|
    tieAllE_range (a := 75) (n := 25) declsE_75 <|
    declsE_100

/-- **E for the declarations**: Γ entails the item of each declaration without sort parameters of
a symbol Γ has, for every H. -/
theorem decls_entailed (H : HookParams) : ∀ it ∈ declItems, Γ (cH H) ⊧ it.pat := by
  intro it hit M _ I hI
  have h1 : (sigItems c).any (·.pat == it.pat) = true := List.all_eq_true.mp decls_in_sig it hit
  obtain ⟨it', hit', he⟩ := List.any_eq_true.mp h1
  rw [← of_decide_eq_true he]
  exact sat_sigItem hI (by rw [sigItems_withHooks]; exact hit')

/-- The symbol declarations of the text with a K builtin file's `Source`, without a `hook`
attribute and without sort parameters, that Γ has, by name. -/
def builtinDeclNames : List String :=
  ["Lbl'-LT-'k'-GT-'",
   "Lbl'UndsLSqBUnds-LT-'-'UndsRSqB'",
   "Lbl'UndsLSqBUnds-LT-'-undef'RSqBUnds'ARRAY-SYNTAX'Unds'Array'Unds'Array'Unds'Int",
   "Lbl'UndsLSqBUndsRSqBUnds'ARRAY-SYNTAX'Unds'KItem'Unds'Array'Unds'Int",
   "Lbl'Unds'in'Unds'keys'LParUndsRParUnds'ARRAY-SYNTAX'Unds'Bool'Unds'Int'Unds'Array",
   "Lblarr'LParUndsCommUndsCommUndsRParUnds'ARRAY-IN-K'Unds'Array'Unds'List'Unds'Int'Unds'KItem",
   "LblensureOffsetList'LParUndsCommUndsCommUndsRParUnds'ARRAY-IN-K'Unds'List'Unds'List'Unds'Int'Unds'KItem",
   "LblfillArray'LParUndsCommUndsCommUndsCommUndsRParUnds'ARRAY-SYNTAX'Unds'Array'Unds'Array'Unds'Int'Unds'Int'Unds'KItem",
   "LblfreshInt'LParUndsRParUnds'INT'Unds'Int'Unds'Int",
   "LblmakeArray'LParUndsCommUndsRParUnds'ARRAY-IN-K'Unds'Array'Unds'Int'Unds'KItem",
   "LblupdateArray'LParUndsCommUndsCommUndsRParUnds'ARRAY-SYNTAX'Unds'Array'Unds'Array'Unds'Int'Unds'List"]

/-- Each names a symbol of Γ. -/
theorem builtinDeclNames_has : builtinDeclNames.all hasSym = true := by decide +kernel

/-- **E for the symbol declarations named in `builtinDeclNames`**: Γ entails the G-arity item
of each such declaration without sort parameters, for every H. -/
theorem builtin_decls_entailed (H : HookParams) :
    ∀ sd ∈ kore.symbolDecls, sd.params = [] → sd.name ∈ builtinDeclNames → Γ (cH H) ⊧ (arityItem sd).pat :=
  fun sd hsd hp hn => decls_entailed H _ (List.mem_append_right _ (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨hsd, by
      simp only [hp, List.isEmpty_nil, Bool.true_and]; exact List.all_eq_true.mp builtinDeclNames_has _ hn⟩)))

/-! ## Consistency for every H -/

def callOrder : List Nat := [
390,386,387,388,
389,391,392,393]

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

/-- **Γ with the step's closure has a model, for every H.** -/
theorem consistent (H : HookParams) : Consistent (cH H) := consistent_of_fnHyp _ (coreOKH H) (fnHypH H)

/-! ## Function functional (16): the `functional` sentences, at values in every model of Γc, from `FnHyp` -/

/- The class holds 16 `functional` sentences, `\exists{R}(Val:S, \equals{S, R}(Val:S, f(K0, …)))`:
15 of sort predicates `isX` (KCore builds them, `Semantics.sortPreds`) and 1 of functions of the
text declared total (69). A model of `Γc` reads the application of a function with a value at every
argument list of its sorts, at values' elements, as that value's element (`LibEv.fnFun_evC`, under
`coreOK`, the clauses' predicates `\top`, no `\exists` in a clause, and the clauses' conditions
decided where `needsWitness` holds). A sort predicate has those values from its own clauses
(`LibEv.sortPredFun_evC`); a function declared total has them from `FnHyp`
(`LibEv.fnFun_evC_withHooks`). `FnHyp`, which the tie states for every H (`fnHypH`), decides the
conditions (its `OpenDecided`). So each sentence holds in every model of `Γc`, and of `Γc` with the
step's closure, at every valuation sending its variables to values, for every H. -/

/-- The sentences' indices. -/
def fnFunIdx : List Nat := [69, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98]

/-- The sentences, in text order. -/
noncomputable def fnFunText : List AxiomDecl := U.all.filter fun ad => fnFunIdx.contains ad.index

theorem fnFun_indices : fnFunText.map (·.index) = fnFunIdx := by decide +kernel

/-- **`fnFunText` is the account's function functional class**: the same indices, each once. -/
theorem fnFun_account : (classOf "function functional").isPerm (fnFunText.map (·.index)) = true := by
  decide +kernel

/-- The sentence is the `functional` sentence of a sort predicate of `c`, with its variables' sorts
the registry's, or of a function of `c` declared total, with its variables' sorts sorts of `c`, over
the one sort variable `R`. -/
noncomputable def fnFunOK (ad : AxiomDecl) : Bool :=
  decide (ad.ax.sortVars = [Rv]) &&
    ((c.sortPreds.any fun fn => decide (ad.ax.pattern = LibEv.funPat c fn.sig) && LibEv.predFunReg c fn.sig) ||
      c.fns.any fun fn => fn.total && decide (ad.ax.pattern = LibEv.funPat c fn.sig) && LibEv.predFunRegS c fn.sig)

theorem fnFun_checked : fnFunText.all fnFunOK = true := by decide +kernel

/-- None of the 16 reads a declaration or an alias. -/
theorem fnFun_trS : fnFunText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by
  decide +kernel

/-- The clauses' predicates are `\top` and no clause binds a variable by `\exists`. -/
theorem fnFun_clauses : c.clausesPreTop = true ∧
    (c.fns.all fun f => f.clauses.all fun cl => cl.exs.isEmpty) = true := by
  decide +kernel

/-- **The function functional sentences hold at values in every model of `Γc`, for every H**
(`EntailsAtValuesΓc`), from `FnHyp` (`fnHypH`). -/
theorem fnFun_at_values (H : HookParams) : ∀ ad ∈ fnFunText, EntailsAtValuesΓc (cH H) ad (trS ad).pat := by
  intro ad had
  rw [of_decide_eq_true (List.all_eq_true.mp fnFun_trS ad had)]
  have hok := List.all_eq_true.mp fnFun_checked ad had
  simp only [fnFunOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hsv, hany | hany⟩ := hok
  · obtain ⟨fn, hfn, hfp⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp
    exact LibEv.sortPredFun_evC_withHooks H coreOK fnFun_clauses.1 (Semantics.fnsNoExs_of_all fnFun_clauses.2)
      (fnHypH H).2.2.2.2.1.2 hfn hfp.2 ad hfp.1 hsv
  · obtain ⟨fn, hfn, hfp⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp
    exact LibEv.fnFun_evC_withHooks H coreOK fnFun_clauses.1 (Semantics.fnsNoExs_of_all fnFun_clauses.2)
      (fnHypH H) hfn hfp.1.1 hfp.2 ad hfp.1.2 hsv

/-- The same in every model of `Γc` with the step's closure, the theory `Consistent` asks a model of. -/
theorem fnFun_at_values_step (H : HookParams) : ∀ ad ∈ fnFunText,
    ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP (Γc (cH H) ∪ Γstep (cH H)) →
      ∀ e, AtValues (cH H) I e ad.ax → ∀ m, (trS ad).pat.interpret I e m :=
  fun ad had M hM I hI => fnFun_at_values H ad had M hM I (fun φ hφ => hI φ (Or.inl hφ))

/-! ## Patterns equal up to the names of their element variables -/

/-- Two element variables correspond under the binders `env` (innermost first): bound by the same
binder pair, or both free and equal. -/
def varRelB : List (EVar × EVar) → EVar → EVar → Bool
  | [], x, y => decide (x = y)
  | (a, b) :: env, x, y => if x = a then decide (y = b) else if y = b then false else varRelB env x y

/-- **Two patterns equal up to a renaming of their element variables** (`env`: corresponding
variables, innermost binder first; the free variables' pairs last). -/
def alphaB {𝕊 : Type} [DecidableEq 𝕊] : List (EVar × EVar) → Pattern 𝕊 → Pattern 𝕊 → Bool
  | env, .evar x, .evar y => varRelB env x y
  | _, .svar X, .svar Y => decide (X = Y)
  | _, .bottom, .bottom => true
  | _, .symbol s, .symbol t => decide (s = t)
  | env, .application p q, .application p' q' => alphaB env p p' && alphaB env q q'
  | env, .implication p q, .implication p' q' => alphaB env p p' && alphaB env q q'
  | env, .existential x p, .existential y q => alphaB ((x, y) :: env) p q
  | env, .mu X p, .mu Y q => decide (X = Y) && alphaB env p q
  | _, _, _ => false

/-- Two valuations agree under `env`: one value at corresponding element variables, the same set
variables. -/
def AgreeV {M : Type} (env : List (EVar × EVar)) (e e' : Valuation M) : Prop :=
  e.evalSvar = e'.evalSvar ∧ ∀ x y, varRelB env x y = true → e.evalEvar x = e'.evalEvar y

theorem agreeV_cons {M : Type} {env : List (EVar × EVar)} {e e' : Valuation M} (h : AgreeV env e e')
    (x y : EVar) (a : M) :
    AgreeV ((x, y) :: env) ⟨Function.update e.evalEvar x a, e.evalSvar⟩ ⟨Function.update e'.evalEvar y a, e'.evalSvar⟩ := by
  refine ⟨h.1, fun x' y' hr => ?_⟩
  simp only [varRelB] at hr
  split at hr
  · rename_i hx
    subst hx
    simp only [decide_eq_true_eq] at hr
    subst hr
    simp [Function.update]
  · rename_i hx
    split at hr
    · cases hr
    · rename_i hy
      simp only [Function.update, hx, hy, dite_false]
      exact h.2 x' y' hr

/-- A valuation that agrees with `e'` under `env`, `env`'s first variables read through `e'`'s
values at their partners. -/
def pullV {M : Type} : List (EVar × EVar) → Valuation M → Valuation M
  | [], e' => e'
  | (a, b) :: env, e' => ⟨Function.update (pullV env e').evalEvar a (e'.evalEvar b), e'.evalSvar⟩

theorem pullV_svar {M : Type} : ∀ (env : List (EVar × EVar)) (e' : Valuation M), (pullV env e').evalSvar = e'.evalSvar
  | [], _ => rfl
  | (_, _) :: _, _ => rfl

theorem agree_pullV {M : Type} : ∀ (env : List (EVar × EVar)) (e' : Valuation M), AgreeV env (pullV env e') e'
  | [], e' => ⟨rfl, fun x y h => by simp only [varRelB, decide_eq_true_eq] at h; subst h; rfl⟩
  | (a, b) :: env, e' => by
    refine ⟨rfl, fun x y hr => ?_⟩
    simp only [varRelB] at hr
    split at hr
    · rename_i hx
      subst hx
      simp only [decide_eq_true_eq] at hr
      subst hr
      simp [pullV, Function.update]
    · rename_i hx
      split at hr
      · cases hr
      · simp only [pullV, Function.update, hx, dite_false]
        exact (agree_pullV env e').2 x y hr

/-- **Patterns equal up to a renaming of element variables have one interpretation**, at valuations
that agree under the renaming. -/
theorem interpret_of_alphaB {𝕊 : Type} [DecidableEq 𝕊] {M : Type} (I : Interpretation 𝕊 M) :
    ∀ (φ ψ : Pattern 𝕊) (env : List (EVar × EVar)) (e e' : Valuation M), alphaB env φ ψ = true →
      AgreeV env e e' → ∀ m, φ.interpret I e m ↔ ψ.interpret I e' m
  | .evar x, .evar y, env, e, e', h, ha, m => by
    simp only [alphaB] at h
    simp only [Pattern.interpret]
    rw [ha.2 x y h]
  | .svar X, .svar Y, env, e, e', h, ha, m => by
    simp only [alphaB, decide_eq_true_eq] at h
    subst h
    simp only [Pattern.interpret]
    rw [ha.1]
  | .bottom, .bottom, _, _, _, _, _, _ => Iff.rfl
  | .symbol s, .symbol t, _, _, _, h, _, _ => by
    simp only [alphaB, decide_eq_true_eq] at h
    subst h; exact Iff.rfl
  | .application p q, .application p' q', env, e, e', h, ha, m => by
    simp only [alphaB, Bool.and_eq_true] at h
    simp only [Pattern.interpret]
    constructor
    · rintro ⟨a, b, h1, h2, h3⟩
      exact ⟨a, b, (interpret_of_alphaB I p p' env e e' h.1 ha a).mp h1,
        (interpret_of_alphaB I q q' env e e' h.2 ha b).mp h2, h3⟩
    · rintro ⟨a, b, h1, h2, h3⟩
      exact ⟨a, b, (interpret_of_alphaB I p p' env e e' h.1 ha a).mpr h1,
        (interpret_of_alphaB I q q' env e e' h.2 ha b).mpr h2, h3⟩
  | .implication p q, .implication p' q', env, e, e', h, ha, m => by
    simp only [alphaB, Bool.and_eq_true] at h
    simp only [Pattern.interpret]
    rw [interpret_of_alphaB I p p' env e e' h.1 ha m, interpret_of_alphaB I q q' env e e' h.2 ha m]
  | .existential x p, .existential y q, env, e, e', h, ha, m => by
    simp only [alphaB] at h
    simp only [Pattern.interpret]
    constructor
    · rintro ⟨a, h1⟩
      exact ⟨a, (interpret_of_alphaB I p q _ _ _ h (agreeV_cons ha x y a) m).mp h1⟩
    · rintro ⟨a, h1⟩
      exact ⟨a, (interpret_of_alphaB I p q _ _ _ h (agreeV_cons ha x y a) m).mpr h1⟩
  | .mu X p, .mu Y q, env, e, e', h, ha, m => by
    simp only [alphaB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Pattern.interpret]
    have hag : ∀ B : Set M, AgreeV env ⟨e.evalEvar, Function.update e.evalSvar X B⟩
        ⟨e'.evalEvar, Function.update e'.evalSvar X B⟩ := fun B => ⟨by simp only; rw [ha.1], ha.2⟩
    constructor
    · intro h1 B hB
      exact h1 B fun m' hm' => hB m' ((interpret_of_alphaB I p q env _ _ h (hag B) m').mp hm')
    · intro h1 B hB
      exact h1 B fun m' hm' => hB m' ((interpret_of_alphaB I p q env _ _ h (hag B) m').mpr hm')
  | .evar _, .svar _, _, _, _, h, _, _ | .evar _, .bottom, _, _, _, h, _, _ | .evar _, .symbol _, _, _, _, h, _, _
  | .evar _, .application _ _, _, _, _, h, _, _ | .evar _, .implication _ _, _, _, _, h, _, _
  | .evar _, .existential _ _, _, _, _, h, _, _ | .evar _, .mu _ _, _, _, _, h, _, _
  | .svar _, .evar _, _, _, _, h, _, _ | .svar _, .bottom, _, _, _, h, _, _ | .svar _, .symbol _, _, _, _, h, _, _
  | .svar _, .application _ _, _, _, _, h, _, _ | .svar _, .implication _ _, _, _, _, h, _, _
  | .svar _, .existential _ _, _, _, _, h, _, _ | .svar _, .mu _ _, _, _, _, h, _, _
  | .bottom, .evar _, _, _, _, h, _, _ | .bottom, .svar _, _, _, _, h, _, _ | .bottom, .symbol _, _, _, _, h, _, _
  | .bottom, .application _ _, _, _, _, h, _, _ | .bottom, .implication _ _, _, _, _, h, _, _
  | .bottom, .existential _ _, _, _, _, h, _, _ | .bottom, .mu _ _, _, _, _, h, _, _
  | .symbol _, .evar _, _, _, _, h, _, _ | .symbol _, .svar _, _, _, _, h, _, _ | .symbol _, .bottom, _, _, _, h, _, _
  | .symbol _, .application _ _, _, _, _, h, _, _ | .symbol _, .implication _ _, _, _, _, h, _, _
  | .symbol _, .existential _ _, _, _, _, h, _, _ | .symbol _, .mu _ _, _, _, _, h, _, _
  | .application _ _, .evar _, _, _, _, h, _, _ | .application _ _, .svar _, _, _, _, h, _, _
  | .application _ _, .bottom, _, _, _, h, _, _ | .application _ _, .symbol _, _, _, _, h, _, _
  | .application _ _, .implication _ _, _, _, _, h, _, _ | .application _ _, .existential _ _, _, _, _, h, _, _
  | .application _ _, .mu _ _, _, _, _, h, _, _
  | .implication _ _, .evar _, _, _, _, h, _, _ | .implication _ _, .svar _, _, _, _, h, _, _
  | .implication _ _, .bottom, _, _, _, h, _, _ | .implication _ _, .symbol _, _, _, _, h, _, _
  | .implication _ _, .application _ _, _, _, _, h, _, _ | .implication _ _, .existential _ _, _, _, _, h, _, _
  | .implication _ _, .mu _ _, _, _, _, h, _, _
  | .existential _ _, .evar _, _, _, _, h, _, _ | .existential _ _, .svar _, _, _, _, h, _, _
  | .existential _ _, .bottom, _, _, _, h, _, _ | .existential _ _, .symbol _, _, _, _, h, _, _
  | .existential _ _, .application _ _, _, _, _, h, _, _ | .existential _ _, .implication _ _, _, _, _, h, _, _
  | .existential _ _, .mu _ _, _, _, _, h, _, _
  | .mu _ _, .evar _, _, _, _, h, _, _ | .mu _ _, .svar _, _, _, _, h, _, _ | .mu _ _, .bottom, _, _, _, h, _, _
  | .mu _ _, .symbol _, _, _, _, h, _, _ | .mu _ _, .application _ _, _, _, _, h, _, _
  | .mu _ _, .implication _ _, _, _, _, h, _, _ | .mu _ _, .existential _ _, _, _, _, h, _, _ => by
    simp [alphaB] at h

/-- **Patterns equal up to a renaming of their element variables hold in the same
interpretations**: `env` pairs the free variables (any list does: the valuation of the first pattern
is read off the second's, `pullV`) and, below binders, the bound ones. -/
theorem satisfies_of_alphaB {𝕊 : Type} [DecidableEq 𝕊] {M : Type} {I : Interpretation 𝕊 M} {φ ψ : Pattern 𝕊}
    {env : List (EVar × EVar)} (h : alphaB env φ ψ = true) (hφ : I ⊧ᴵ φ) : I ⊧ᴵ ψ :=
  fun e' m => (interpret_of_alphaB I φ ψ env (pullV env e') e' h (agree_pullV env e') m).mp (hφ _ m)

/-- The free element variables of a pattern, in order of occurrence (`bound`: the binders passed). -/
def freeEV {𝕊 : Type} : List EVar → Pattern 𝕊 → List EVar
  | bound, .evar x => if x ∈ bound then [] else [x]
  | _, .svar _ => []
  | _, .bottom => []
  | _, .symbol _ => []
  | bound, .application p q => freeEV bound p ++ freeEV bound q
  | bound, .implication p q => freeEV bound p ++ freeEV bound q
  | bound, .existential x p => freeEV (x :: bound) p
  | bound, .mu _ p => freeEV bound p

/-- The pairing of two patterns' free element variables in order of first occurrence. -/
def freeMap {𝕊 : Type} (φ ψ : Pattern 𝕊) : List (EVar × EVar) :=
  (freeEV [] φ).eraseDups.zip (freeEV [] ψ).eraseDups

/-- The items `its` are the translations (by `tr`) of the sentences `ads`, one for one, up to a
renaming of element variables (`freeMap` pairs the free ones), both ways. -/
def alignB (tr : AxiomDecl → Item) (its : List Item) (ads : List AxiomDecl) : Bool :=
  its.length == ads.length &&
    (its.zip ads).all fun p => alphaB (freeMap p.1.pat (tr p.2).pat) p.1.pat (tr p.2).pat &&
      alphaB (freeMap (tr p.2).pat p.1.pat) (tr p.2).pat p.1.pat

theorem align_pair {tr : AxiomDecl → Item} {its : List Item} {ads : List AxiomDecl} (h : alignB tr its ads = true)
    (i : Nat) (hi : i < its.length) (hj : i < ads.length) :
    alphaB (freeMap its[i].pat (tr ads[i]).pat) its[i].pat (tr ads[i]).pat = true ∧
      alphaB (freeMap (tr ads[i]).pat its[i].pat) (tr ads[i]).pat its[i].pat = true := by
  simp only [alignB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hm : (its[i], ads[i]) ∈ its.zip ads :=
    List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hi, hj⟩, by simp⟩
  simpa using h.2 _ hm

/-- Each sentence's translation is entailed by its item. -/
theorem align_text {tr : AxiomDecl → Item} {its : List Item} {ads : List AxiomDecl} (h : alignB tr its ads = true)
    {ad : AxiomDecl} (had : ad ∈ ads) : ∃ it ∈ its, ∃ env, alphaB env it.pat (tr ad).pat = true := by
  have hl : its.length = ads.length := by simp only [alignB, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  obtain ⟨i, hj, rfl⟩ := List.getElem_of_mem had
  exact ⟨its[i]'(hl ▸ hj), List.getElem_mem _, _, (align_pair h i (hl ▸ hj) hj).1⟩

/-- Each item is entailed by its sentence's translation. -/
theorem align_item {tr : AxiomDecl → Item} {its : List Item} {ads : List AxiomDecl} (h : alignB tr its ads = true)
    {it : Item} (hit : it ∈ its) : ∃ ad ∈ ads, ∃ env, alphaB env (tr ad).pat it.pat = true := by
  have hl : its.length = ads.length := by simp only [alignB, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hit
  exact ⟨ads[i]'(hl ▸ hi), List.getElem_mem _, _, (align_pair h i hi (hl ▸ hi)).2⟩

/-! ## Γ under every interpretation reads the same equations and rules -/

kernel_rfl fnItems_withHooks : ∀ (c : Semantics) (H : HookParams), fnItems (c.withHooks H) = fnItems c
kernel_rfl ruleItems_withHooks : ∀ (c : Semantics) (H : HookParams), ruleItems (c.withHooks H) = ruleItems c

theorem mem_Γ_fns {c : Semantics} {φ : P} (h : ΓFns c φ) : Γ c φ := Or.inl (Or.inl (Or.inr h))

/-! ## Function equations (39 sentences) -/

/-- The axioms of Γ's equations, in `fnItems`'s order. -/
noncomputable def fnAxioms (c : Semantics) : List Kore.Axiom :=
  c.allFns.flatMap fun f => (fnEquationsK c f).filterMap fun
    | .axiom a => some a
    | _ => none

theorem fnItems_eq : fnItems c = (fnAxioms c).map fun a => trAxiom [] [] ⟨0, "kernel", a⟩ := by kernel_rfl

/-- The text sentences of Γ's 39 equations, in `fnItems`'s order. -/
noncomputable def fnText : List AxiomDecl :=
  [U.ax177, U.ax178, U.ax179, U.ax180, U.ax195, U.ax211, U.ax212, U.ax213, U.ax250, U.ax271,
   U.ax233, U.ax241, U.ax240, U.ax239, U.ax238, U.ax245, U.ax244, U.ax247, U.ax246, U.ax243,
   U.ax242, U.ax222, U.ax221, U.ax232, U.ax231, U.ax228, U.ax227, U.ax230, U.ax229, U.ax235,
   U.ax234, U.ax237, U.ax236, U.ax224, U.ax223, U.ax226, U.ax225, U.ax220, U.ax219]

/-- **The items of the other equations are their sentences' translations, pattern for pattern**
(one kernel decision). -/
theorem fn_shape_but_owise : ((fnItems c).eraseIdx 3).map (·.pat) =
    (fnText.eraseIdx 3).map (trS · |>.pat) := by
  rw [fnItems_eq]; decide +kernel

/-- The items of the `[owise]` equation are not their sentences' translations as written: the text
writes the exclusion's bound variable under its own name. -/
theorem owise_not_literal : ((fnItems c).drop 3 |>.take 1).map (·.pat) ≠
    ((fnText.drop 3).take 1).map (trS · |>.pat) := by
  rw [fnItems_eq]; decide +kernel

/-- **Each of Γ's equations is the translation of its text sentence up to a renaming of element
variables, free and bound**, both ways (one kernel decision). -/
theorem fn_align : alignB trS (fnItems c) fnText = true := by
  rw [fnItems_eq]; decide +kernel

/-- **`fnText` is the account's function-equation class**: the same indices, each once. -/
theorem fns_account : (classOf "function equation").isPerm (fnText.map (·.index)) = true := by decide +kernel

/-- **E for the equations**: Γ entails each, for every H. -/
theorem fns_entailed (H : HookParams) : ∀ ad ∈ fnText, Γ (cH H) ⊧ (trS ad).pat := by
  intro ad had M _ I hI
  obtain ⟨it, hit, _, hα⟩ := align_text fn_align had
  exact satisfies_of_alphaB hα (hI _ (mem_Γ_fns (Or.inl ⟨it, by rw [fnItems_withHooks]; exact hit, rfl⟩)))

/-- **The converse for `fnItems`**: the j-th item is a consequence of `fnText[j]`. -/
theorem fns_from_text (H : HookParams) :
    ∀ (j : Nat) (it : Item), (fnItems (cH H))[j]? = some it →
      ∃ ad, fnText[j]? = some ad ∧ (itemsPremises [trS ad] ⊧ it.pat) := by
  intro j it hj
  rw [fnItems_withHooks] at hj
  have hl : (fnItems c).length = fnText.length := by
    have := fn_align; simp only [alignB, Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  obtain ⟨hjl, hjit⟩ := List.getElem?_eq_some_iff.mp hj
  have hjt : j < fnText.length := hl ▸ hjl
  refine ⟨fnText[j], List.getElem?_eq_getElem hjt, fun {M} _ {I} hI => ?_⟩
  have hα := (align_pair fn_align j hjl hjt).2
  rw [hjit] at hα
  exact satisfies_of_alphaB hα (hI _ (Or.inl ⟨trS fnText[j], List.mem_singleton_self _, rfl⟩))

/-- The priority each function sentence's attributes state is the priority of the clause whose
item is the sentence's translation, item by item in `fnItems`'s order. -/
theorem fn_prios : fnText.map (fun ad => AttrsAgree.prioOf ad.ax.attributes) =
    c.allFns.flatMap (fun f => f.clauses.map (·.prio)) := by decide +kernel

/-! ## No junk -/

/-- `\or{S}(\top{S}(), \bottom{S}())` as an axiom: `⊤ ⇒ (⊤_S ∨ ⊥_S ≡ ⟦S⟧)`. -/
def orTopBot (S : P) : P := conjList [] ⇒ (sOr S (sTop S) (sBot S) ≡ inhOf S)

theorem orTopBot_valid {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) {S : P}
    (hS : S.isFreeEvar topVar = false) : I ⊧ᴵ orTopBot S := by
  intro e m
  unfold orTopBot
  rw [interpret_impl]
  intro _
  rw [interp_equal hD]
  intro a
  rw [interp_sOr, interp_sTop hD hS]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩

theorem nj114 : (trS U.ax114).pat = orTopBot (sym (.sort "SortBool")) := by decide +kernel
theorem nj119 : (trS U.ax119).pat = orTopBot (sym (.sort "SortInt")) := by decide +kernel
theorem nj122 : (trS U.ax122).pat = orTopBot (sym (.sort "SortKConfigVar")) := by decide +kernel

/-- **E for the no-junk sentences of the sorts without generators**: logical truths, entailed by
Γ for every H. -/
theorem nojunk_trivial_entailed (H : HookParams) :
    ∀ ad ∈ [U.ax114, U.ax119, U.ax122], Γ (cH H) ⊧ (trS ad).pat := by
  intro ad had M _ I hI
  have hD := defOK hI
  simp only [List.mem_cons, List.not_mem_nil, or_false] at had
  rcases had with rfl | rfl | rfl
  · rw [nj114]; exact orTopBot_valid hD rfl
  · rw [nj119]; exact orTopBot_valid hD rfl
  · rw [nj122]; exact orTopBot_valid hD rfl

set_option maxHeartbeats 1000000 in
/-- **No junk of the sorts with generators**: the translation of each sentence is the pattern of
one of Γ's constructor items. -/
theorem nojunk_items : ∀ ad ∈ [U.ax113, U.ax115, U.ax116, U.ax117, U.ax118, U.ax120, U.ax121],
    (consItemsK c).any (·.pat == (trS ad).pat) = true := by decide +kernel

kernel_rfl consItemsK_withHooks : ∀ (c : Semantics) (H : HookParams), consItemsK (c.withHooks H) = consItemsK c

/-- **E for those**: Γ entails each, for every H. -/
theorem nojunk_items_entailed (H : HookParams) : ∀ ad ∈ [U.ax113, U.ax115, U.ax116, U.ax117, U.ax118, U.ax120, U.ax121],
    Γ (cH H) ⊧ (trS ad).pat := by
  intro ad had M _ I hI
  obtain ⟨it, hit, he⟩ := List.any_eq_true.mp (nojunk_items ad had)
  rw [← of_decide_eq_true he]
  exact sat_cons hI (Or.inl ⟨it, by rw [consItemsK_withHooks]; exact hit, rfl⟩)

/-- KItem's no-junk sentence is the item over KItem's generators in the text's order, the same
generators as `Semantics.gens` lists, in another order. -/
theorem nojunk_kitem_order : (trS U.ax123).pat =
    (KoreAML.Cons.noJunkItem (c.sortName Srt.kitem) ((gensInOrder c defn.pres Srt.kitem).map (Gen.toK c))).pat := by
  decide +kernel
theorem nojunk_kitem_members :
    ((gensInOrder c defn.pres Srt.kitem).map (Gen.toK c)).isPerm ((c.gens Srt.kitem).map (Gen.toK c)) = true := by
  decide +kernel

/-- **E for KItem's no junk (123)**, for every H (`noJunkItem_of_subset`). -/
theorem nojunk_kitem_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax123).pat := by
  intro M _ I hI
  rw [nojunk_kitem_order]
  refine noJunkItem_of_subset (defOK hI) (gs := (c.gens Srt.kitem).map (Gen.toK c))
    (fun g hg => (List.isPerm_iff.mp nojunk_kitem_members).mem_iff.mpr hg) ?_
  exact sat_cons hI (Or.inl ⟨_, noJunkItem_mem (c := cH H) (N := Srt.kitem)
    (show Srt.kitem ∈ consSorts c by decide +kernel) (show (c.gens Srt.kitem).isEmpty = false by decide +kernel), rfl⟩)

/-! ## The constructor sentences: functional, subsort, injectivity, distinctness -/

/-- The constructor sentences `tieConsB` decides, in text order. -/
noncomputable def consText : List AxiomDecl :=
  [U.ax4, U.ax5, U.ax6, U.ax7, U.ax8, U.ax9, U.ax10, U.ax11, U.ax12, U.ax13, U.ax14, U.ax15,
   U.ax16, U.ax17, U.ax18, U.ax22, U.ax23, U.ax24, U.ax25, U.ax26, U.ax27, U.ax28, U.ax29, U.ax79,
   U.ax80, U.ax103, U.ax104]

theorem cons_checked : consText.all (fun ad => tieConsB c ad.ax) = true := by decide +kernel

theorem cons_trS : consText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by
  decide +kernel

/-- **E for the constructor sentences**: Γ entails each, for every H. -/
theorem cons_entailed (H : HookParams) : ∀ ad ∈ consText, Γ (cH H) ⊧ (trS ad).pat := by
  intro ad had M _ I hI
  rw [of_decide_eq_true (List.all_eq_true.mp cons_trS ad had)]
  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)
  exact tieCons_entailed (c := cH H) (a := ad.ax)
    ((tieConsB_withHooks c H ad.ax).trans (List.all_eq_true.mp cons_checked ad had)) ad.index ad.module hI

/-! ## Set idempotence (61): refuted -/

section Idem
variable (H : HookParams)

/-- The text's variable `K:SortSet{}`. -/
def kVar : Kore.Pattern := KoreAML.ev "K" (KoreAML.srt "Set")

theorem idem_pattern : U.ax61.ax.pattern = .equals (srtOf c Srt.set) KoreAML.R (symApp c setConcat [kVar, kVar]) kVar := by
  decide +kernel
theorem idem_trS : (trS U.ax61).pat = (trAxiom [] [] U.ax61).pat := by decide +kernel

/-- `0` as a KItem, and the set `SetItem(0)`. -/
def a0 : GroundTerm := .inj Srt.int Srt.kitem (.dv Srt.int (.int 0))
def s1 : GroundTerm := .set Srt.set [a0]

theorem s1_sort : (cH H).sortOf s1 = some Srt.set := by rw [Semantics.sortOf_withHooks _ _ noRaw]; decide +kernel
theorem concat_sig : (⟨setConcat, [Srt.set, Srt.set], Srt.set⟩ : CtorSig) ∈ hookSigs := by decide +kernel
theorem concat_args : (cH H).sortsOf [s1, s1] = some [Srt.set, Srt.set] := by
  rw [Semantics.sortsOf_withHooks _ _ noRaw]; decide +kernel
theorem concat_none : hook setConcat [s1, s1] = some none := by decide +kernel
theorem concat_heard : silent setConcat [s1, s1] = false := by decide +kernel
theorem set_numbered : Srt.set < nRegSorts + (cH H).sortNames.length :=
  (by decide +kernel : Srt.set < nRegSorts + c.sortNames.length)
theorem set_name : (cH H).sortName Srt.set = "Set" := (by decide +kernel : c.sortName Srt.set = "Set")
theorem idem_vars : (U.ax61.ax.sortVars.map KoreAML.sortVarKey ++ KoreAML.freeOf [] U.ax61.ax.pattern).eraseDups =
    [.sortVar "R", .evar "K" (KoreAML.srt "Set")] := by decide +kernel
theorem idem_sort : KoreAML.sortOf [] U.ax61.ax.pattern = some KoreAML.R := by decide +kernel
theorem symApp_withHooks (f : Sym) (ps : List Kore.Pattern) : symApp (cH H) f ps = symApp c f ps := rfl

/-- **Sentence 61 is refuted, for every H**: Γ with it has no model. At `K = SetItem(0)` the
sentence says `_Set_(K, K)` denotes `K`'s element, and `ΓDomains` (the hook's graph, the two sets
sharing a member) says it denotes nothing. -/
theorem idem_refuted : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),
    I ⊧ᴵP Γ (cH H) → ¬ (I ⊧ᴵ (trS U.ax61).pat) := by
  intro M _ I hI hax
  rw [idem_trS] at hax
  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := cH H))
  obtain ⟨σS, hσS1, hσS2⟩ := sortSing hI (set_numbered H)
  rw [set_name] at hσS1
  obtain ⟨hes, hesort⟩ := elemOf_spec hI (s1_sort H) KoreAML.val0
  rw [set_name] at hesort
  let a := elemOf (cH H) I s1
  have ha : KoreAML.Inh I σS a := (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσS1).mp hesort
  let tbl : KoreAML.VarTable := KoreAML.tableOf U.ax61.ax.sortVars U.ax61.ax.pattern
  let val : KoreAML.VarKey → M := fun
    | .sortVar _ => σS
    | _ => a
  let e' : Valuation M := valOf tbl val
  have hRmem : KoreAML.VarKey.sortVar "R" ∈ tbl := by decide +kernel
  have hKmem : KoreAML.VarKey.evar "K" (KoreAML.srt "Set") ∈ tbl := by decide +kernel
  have hRv : ∀ b, (KoreAML.trSort tbl KoreAML.R).interpret I e' b ↔ b = σS := fun b => by
    rw [trSort_R, KoreAML.interp_evar, valOf_ev hRmem]
  have hKv : e'.evalEvar (tbl.ev (.evar "K" (KoreAML.srt "Set"))) = a := valOf_ev hKmem
  have hg : ∀ k ∈ (U.ax61.ax.sortVars.map KoreAML.sortVarKey ++ KoreAML.freeOf [] U.ax61.ax.pattern).eraseDups,
      ∀ m, (KoreAML.guardOf tbl k).interpret I e' m := by
    intro k hk m
    rw [idem_vars] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [KoreAML.interp_guard_sortVar hD, valOf_ev hRmem]
      exact hσS2
    · rw [List.mem_singleton.mp hk, KoreAML.interp_guard_evar hD, trSort_srt, hKv]
      exact hesort
  have hP := (KoreAML.trAxiom_at hD hax e' hg a).mpr (by
    rw [idem_sort]
    show (KoreAML.inhOf (KoreAML.trSort tbl KoreAML.R)).interpret I e' a
    rw [KoreAML.interp_inhOf_of hRv]; exact ha)
  have hP : (KoreAML.tr ⟨tbl, []⟩ (.equals (srtOf c Srt.set) KoreAML.R (symApp c setConcat [kVar, kVar]) kVar)).interpret
      I e' a := by
    have := hP; simp only [tbl] at this ⊢; rw [idem_pattern] at this ⊢; exact this
  have hS : ∀ b, (KoreAML.trSort tbl (srtOf c Srt.set)).interpret I e' b ↔ b = σS := fun b => by
    unfold srtOf; rw [show c.sortName Srt.set = "Set" from set_name H, trSort_srt]; exact hσS1 b
  rw [KoreAML.tr, KoreAML.interp_sEquals hD hc hS hRv hσS2 hσS2] at hP
  obtain ⟨-, hall⟩ := hP
  have hK : ∀ b, (KoreAML.tr ⟨tbl, []⟩ kVar).interpret I e' b ↔ b = a := fun b => by
    unfold kVar KoreAML.ev
    rw [KoreAML.tr, KoreAML.interp_evar]
    show b = e'.evalEvar (tbl.ev (.evar "K" (KoreAML.srt "Set"))) ↔ b = a
    rw [hKv]
  have happ := (hall a ha).mpr ((hK a).mpr rfl)
  rw [tr_symApp, KoreAML.trArgs_cons, KoreAML.trArgs_cons, KoreAML.trArgs_nil] at happ
  have hden : (KoreAML.den (symApp (cH H) setConcat (GroundTerm.koreList (cH H) [s1, s1]))).interpret I KoreAML.val0 a := by
    unfold KoreAML.den
    rw [symApp_withHooks, tr_symApp]
    simp only [GroundTerm.koreList]
    rw [KoreAML.trArgs_cons, KoreAML.trArgs_cons, KoreAML.trArgs_nil]
    obtain ⟨f1, b1, hf1, hb1, h1⟩ := KoreAML.interp_app.mp happ
    obtain ⟨f0, b0, hf0, hb0, h0⟩ := KoreAML.interp_app.mp hf1
    refine KoreAML.interp_app.mpr ⟨f1, b1, KoreAML.interp_app.mpr ⟨f0, b0, ?_, (hes b0).mpr ((hK b0).mp hb0), h0⟩,
      (hes b1).mpr ((hK b1).mp hb1), h1⟩
    exact (sym_congr (e := KoreAML.val0) (e' := e') _ f0).mpr hf0
  have hgraph := sat_dom hI (Or.inl ⟨_, [s1, s1], none, concat_sig, concat_args H, concat_none,
    fun _ => concat_heard, rfl⟩)
  exact ((KoreAML.interp_equal hD).mp (hgraph KoreAML.val0 default) a).mp hden

end Idem


/-! ## Library sample: sentence 163, `I -Int 0 = I` (a `simplification`), at values (Ev) -/

def vI : Kore.Pattern := KoreAML.ev "VarI" (KoreAML.srt "Int")
def kI : VarKey := .evar "VarI" (KoreAML.srt "Int")

theorem s166_trS : (trS U.ax163).pat = (trAxiom [] [] U.ax163).pat := by decide +kernel
theorem s166_pattern : U.ax163.ax.pattern = .implies KoreAML.R (.top KoreAML.R)
    (.equals (KoreAML.srt "Int") KoreAML.R (.app ⟨⟨"Lbl'Unds'-Int'Unds'"⟩⟩ [] [vI, .dv (KoreAML.srt "Int") "0"])
      (.and (KoreAML.srt "Int") [vI, .top (KoreAML.srt "Int")])) := by decide +kernel
theorem s166_free : (U.ax163.ax.sortVars.map sortVarKey ++ freeOf [] U.ax163.ax.pattern).eraseDups = [.sortVar "R", kI] := by
  decide +kernel
theorem s166_sortVars : U.ax163.ax.sortVars = [KoreAML.Rv] := by decide +kernel
theorem sub_name (H : HookParams) : (cH H).symName intSub = "Lbl'Unds'-Int'Unds'" ∧ instDecode? "Lbl'Unds'-Int'Unds'" = none :=
  (by decide +kernel : c.symName intSub = "Lbl'Unds'-Int'Unds'" ∧ instDecode? "Lbl'Unds'-Int'Unds'" = none)
theorem den_int0 (H : HookParams) : den (cH H) (KCore.int 0) = KoreAML.sym (.dv "0") ⬝ KoreAML.sym (.sort "SortInt") := by
  show den c (KCore.int 0) = _; decide +kernel
theorem int_numbered (H : HookParams) : Srt.int < nRegSorts + (cH H).sortNames.length :=
  (by decide +kernel : Srt.int < nRegSorts + c.sortNames.length)
theorem int_name (H : HookParams) : (cH H).sortName Srt.int = "Int" := (by decide +kernel : c.sortName Srt.int = "Int")

/-- **Sentence 163 holds at every value of `I`, in every model of Γ, for every H** (Ev): where `I`
denotes the element of the integer `n`, the translated sentence holds. From `ΓDomains`' graph of
`-Int` at `[n, 0]`, which is `n` for every `n`. -/
theorem lib166 (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Γ (cH H))
    (n : Int) (e : Valuation M)
    (he : e.evalEvar ((tableOf U.ax163.ax.sortVars U.ax163.ax.pattern).ev kI) = elemOf (cH H) I (KCore.int n)) :
    Valuation.satifies I e (trS U.ax163).pat := by
  intro m
  rw [s166_trS]
  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := cH H))
  unfold trAxiom
  dsimp only
  rw [s166_free]
  generalize ht : tableOf U.ax163.ax.sortVars U.ax163.ax.pattern = t at he ⊢
  rw [s166_pattern]
  rw [interpret_impl]
  intro hg
  simp only [List.map, conjList, interpret_conj] at hg
  have hR := (interp_guard_sortVar hD).mp hg.1
  have hIg := (interp_guard_evar hD).mp hg.2
  rw [interp_equal hD]
  intro a
  obtain ⟨σI, hσI1, hσI2⟩ := sortSing hI (int_numbered H)
  rw [int_name] at hσI1
  have hS : ∀ b, (trSort t (KoreAML.srt "Int")).interpret I e b ↔ b = σI := fun b => by
    rw [trSort_srt]; exact hσI1 b
  have hRv : ∀ b, (trSort t KoreAML.R).interpret I e b ↔ b = e.evalEvar (t.ev (.sortVar "R")) := fun b => by
    rw [trSort_R, KoreAML.interp_evar]
  obtain ⟨hes, hesort⟩ := elemOf_spec hI (show (cH H).sortOf (KCore.int n) = some Srt.int from rfl) e
  obtain ⟨hes0, -⟩ := elemOf_spec hI (show (cH H).sortOf (KCore.int 0) = some Srt.int from rfl) e
  have hgraph := sat_dom hI (Or.inl ⟨⟨intSub, [Srt.int, Srt.int], Srt.int⟩, [KCore.int n, KCore.int 0], some (KCore.int (n - 0)),
    by decide +kernel, rfl, rfl, fun h => absurd h (by simp), rfl⟩)
  have hg2 := (KoreAML.interp_equal hD).mp (hgraph e default)
  simp only [Int.sub_zero] at hg2
  -- the left side at `e` is the graph's application
  have hL : ∀ b, (tr ⟨t, []⟩ (.app ⟨⟨"Lbl'Unds'-Int'Unds'"⟩⟩ [] [vI, .dv (KoreAML.srt "Int") "0"])).interpret I e b ↔
      (KoreAML.den (symApp (cH H) intSub (GroundTerm.koreList (cH H) [KCore.int n, KCore.int 0]))).interpret I e b := by
    intro b
    have h1 : tr ⟨t, []⟩ (.app ⟨⟨"Lbl'Unds'-Int'Unds'"⟩⟩ [] [vI, .dv (KoreAML.srt "Int") "0"]) =
        (KoreAML.sym (.symbol "Lbl'Unds'-Int'Unds'") ⬝ .evar (t.ev kI)) ⬝ (KoreAML.sym (.dv "0") ⬝ KoreAML.sym (.sort "SortInt")) := rfl
    have h2 : KoreAML.den (symApp (cH H) intSub (GroundTerm.koreList (cH H) [KCore.int n, KCore.int 0])) =
        (KoreAML.sym (.symbol "Lbl'Unds'-Int'Unds'") ⬝ den (cH H) (KCore.int n)) ⬝ den (cH H) (KCore.int 0) := by
      rw [symApp_noInst (c := cH H) (f := intSub) (by rw [(sub_name H).1]; exact (sub_name H).2), (sub_name H).1]; rfl
    rw [h1, h2]
    refine interp_app_congr (fun m => interp_app_congr (fun _ => Iff.rfl) (fun m => ?_) m) (fun m => ?_) b
    · rw [interp_evar, he, hes]
    · rw [den_int0]
  simp only [sortOf]
  rw [KoreAML.tr, interp_sImp]
  constructor
  · exact fun h => h.1
  · intro ha
    refine ⟨ha, fun _ => ?_⟩
    rw [KoreAML.tr, interp_sEquals hD hc hS hRv hσI2 hR]
    refine ⟨(interp_inhOf_of hRv).mp ha, fun b hb => ?_⟩
    rw [hL b, hg2 b, hes b]
    rw [KoreAML.tr]
    show _ ↔ (sAnd (tr ⟨t, []⟩ vI) (tr ⟨t, []⟩ (.top (KoreAML.srt "Int")))).interpret I e b
    rw [interp_sAnd, KoreAML.tr]
    show _ ↔ (Pattern.evar (t.ev kI)).interpret I e b ∧ (sTop (trSort t (KoreAML.srt "Int"))).interpret I e b
    rw [interp_evar, he, interp_sTop hD (by rw [trSort_srt]; rfl), interp_inhOf_of hS]
    exact ⟨fun h => ⟨h, hb⟩, And.left⟩


theorem shapesOK_c : c.shapesOK = true := by decide +kernel

/-- The one sort named `Int` is the registry's. -/
theorem int_of_name (S : Srt) (h : KoreAML.srt (c.sortName S) = KoreAML.srt "Int") : S = Srt.int := by
  by_cases hS : S < nRegSorts + c.sortNames.length
  · exact (by decide +kernel : ∀ S ∈ List.range (nRegSorts + c.sortNames.length),
      KoreAML.srt (c.sortName S) = KoreAML.srt "Int" → S = Srt.int) S (List.mem_range.mpr hS) h
  · exfalso
    have hlt : ¬ S < nRegSorts := fun h' => hS (Nat.lt_of_lt_of_le h' (Nat.le_add_right _ _))
    have hge : c.sortNames.length ≤ S - nRegSorts :=
      Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_of_not_lt hS)
    have he : c.sortName S = "" := by
      unfold Semantics.sortName
      simp only [hlt, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    rw [he] at h
    exact absurd h (by decide)
/-- **Sentence 163 is entailed at values** (`EntailsAtValues`, direction Ev), for every H: a
valuation that sends the sentence's one free variable to a value's element sends it to an
integer's, where `lib166` gives the sentence. -/
theorem lib166_at_values (H : HookParams) : EntailsAtValues (cH H) U.ax163 (trS U.ax163).pat := by
  intro M _ I hI e hat m
  obtain ⟨v, S, hS, hv, hden⟩ := hat "VarI" (KoreAML.srt "Int") (by decide +kernel)
  have hS' : S = Srt.int := int_of_name S hS
  subst hS'
  obtain ⟨n, rfl⟩ := shape_int shapesOK_c (by rw [← Semantics.sortOf_withHooks _ H noRaw]; exact hv)
  exact lib166 H hI n e (((elemOf_spec hI hv e).1 _).mp hden) m


/-! ## The converse over Γ's content -/

theorem ruleItems_nil : ruleItems c = [] := by kernel_rfl

/-- The parts of Γ that are no sentence's translation: the families. -/
def Families (H : HookParams) : Premises KoreAML.Sym :=
  ΓSig (cH H) ∪ ΓCons (cH H) ∪ ΓDomains (cH H) ∪ ΓColls (cH H) ∪ ΓFallback (cH H)

/-- The function sentences as written, with definedness, and the families. -/
def Pre (H : HookParams) : Premises KoreAML.Sym :=
  (fun φ => (∃ ad ∈ fnText, (trS ad).pat = φ) ∨ ∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ∪ Families H

/-- **The origin of each premise of Γ**: a function equation is the translation of a text
sentence up to a renaming of element variables; the text has no rule, so Γ has no rule item;
everything else is one of the five parts defined by predicates (`Families`), or definedness. -/
theorem gamma_origin (H : HookParams) : ∀ φ, Γ (cH H) φ →
    (∃ ad ∈ fnText, ∃ env, alphaB env (trS ad).pat φ = true) ∨ Families H φ ∨
      (∃ x : EVar, φ = @definedness KoreAML.Sym _ x) := by
  intro φ h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  · rcases h with ⟨it, hit, rfl⟩ | hx
    · rw [fnItems_withHooks] at hit
      exact Or.inl (align_item fn_align hit)
    · exact Or.inr (Or.inr hx)
  · rcases h with ⟨it, hit, rfl⟩ | hx
    · rw [ruleItems_withHooks, ruleItems_nil] at hit; cases hit
    · exact Or.inr (Or.inr hx)
  · exact Or.inr (Or.inl (Or.inr h))

/-- Every premise of Γ is a consequence of `Pre`. -/
theorem gamma_from (H : HookParams) : ∀ φ, Γ (cH H) φ → Pre H ⊧ φ := by
  intro φ h M _ I hI
  rcases gamma_origin H φ h with ⟨ad, had, _, hα⟩ | hf | hx
  · exact satisfies_of_alphaB hα (hI _ (Or.inl (Or.inl ⟨ad, had, rfl⟩)))
  · exact hI _ (Or.inr hf)
  · exact hI _ (Or.inl (Or.inr hx))

end KCore.TieE6ModArray

#check @KCore.TieE6ModArray.noRaw
#check @KCore.TieE6ModArray.readsConfined_c
#check @KCore.TieE6ModArray.userAxioms_eq
#check @KCore.TieE6ModArray.coreOK
#check @KCore.TieE6ModArray.wf_defn
#check @KCore.TieE6ModArray.account
#check @KCore.TieE6ModArray.account_sizes
#check @KCore.TieE6ModArray.account_classes
#check @KCore.TieE6ModArray.account_absent
#check @KCore.TieE6ModArray.absent_closed
#check @KCore.TieE6ModArray.absent_proj_below_c
#check @KCore.TieE6ModArray.absent_proj_below
#check @KCore.TieE6ModArray.lists_in_account
#check @KCore.TieE6ModArray.attrs_agree
#check @KCore.TieE6ModArray.sig_origin_but_next
#check @KCore.TieE6ModArray.decls_entailed
#check @KCore.TieE6ModArray.consistent
#check @KCore.TieE6ModArray.fnFun_indices
#check @KCore.TieE6ModArray.fnFun_account
#check @KCore.TieE6ModArray.fnFun_checked
#check @KCore.TieE6ModArray.fnFun_trS
#check @KCore.TieE6ModArray.fnFun_at_values
#check @KCore.TieE6ModArray.fnFun_at_values_step
#check @KCore.TieE6ModArray.fn_shape_but_owise
#check @KCore.TieE6ModArray.owise_not_literal
#check @KCore.TieE6ModArray.fn_align
#check @KCore.TieE6ModArray.fns_account
#check @KCore.TieE6ModArray.fns_entailed
#check @KCore.TieE6ModArray.fns_from_text
#check @KCore.TieE6ModArray.fn_prios
#check @KCore.TieE6ModArray.gamma_origin
#check @KCore.TieE6ModArray.gamma_from
#check @KCore.TieE6ModArray.text_nextless
#check @KCore.TieE6ModArray.builtin_decls_entailed
#check @KCore.TieE6ModArray.nojunk_trivial_entailed
#check @KCore.TieE6ModArray.nojunk_items_entailed
#check @KCore.TieE6ModArray.nojunk_kitem_entailed
#check @KCore.TieE6ModArray.cons_entailed
#check @KCore.TieE6ModArray.idem_refuted
#check @KCore.TieE6ModArray.lib166
#check @KCore.TieE6ModArray.lib166_at_values
#print axioms KCore.TieE6ModArray.noRaw
#print axioms KCore.TieE6ModArray.readsConfined_c
#print axioms KCore.TieE6ModArray.userAxioms_eq
#print axioms KCore.TieE6ModArray.coreOK
#print axioms KCore.TieE6ModArray.wf_defn
#print axioms KCore.TieE6ModArray.account
#print axioms KCore.TieE6ModArray.account_sizes
#print axioms KCore.TieE6ModArray.account_classes
#print axioms KCore.TieE6ModArray.account_absent
#print axioms KCore.TieE6ModArray.absent_closed
#print axioms KCore.TieE6ModArray.absent_proj_below_c
#print axioms KCore.TieE6ModArray.absent_proj_below
#print axioms KCore.TieE6ModArray.lists_in_account
#print axioms KCore.TieE6ModArray.attrs_agree
#print axioms KCore.TieE6ModArray.sig_origin_but_next
#print axioms KCore.TieE6ModArray.decls_entailed
#print axioms KCore.TieE6ModArray.consistent
#print axioms KCore.TieE6ModArray.fnFun_indices
#print axioms KCore.TieE6ModArray.fnFun_account
#print axioms KCore.TieE6ModArray.fnFun_checked
#print axioms KCore.TieE6ModArray.fnFun_trS
#print axioms KCore.TieE6ModArray.fnFun_at_values
#print axioms KCore.TieE6ModArray.fnFun_at_values_step
#print axioms KCore.TieE6ModArray.fn_shape_but_owise
#print axioms KCore.TieE6ModArray.owise_not_literal
#print axioms KCore.TieE6ModArray.fn_align
#print axioms KCore.TieE6ModArray.fns_account
#print axioms KCore.TieE6ModArray.fns_entailed
#print axioms KCore.TieE6ModArray.fns_from_text
#print axioms KCore.TieE6ModArray.fn_prios
#print axioms KCore.TieE6ModArray.gamma_origin
#print axioms KCore.TieE6ModArray.gamma_from
#print axioms KCore.TieE6ModArray.text_nextless
#print axioms KCore.TieE6ModArray.builtin_decls_entailed
#print axioms KCore.TieE6ModArray.nojunk_trivial_entailed
#print axioms KCore.TieE6ModArray.nojunk_items_entailed
#print axioms KCore.TieE6ModArray.nojunk_kitem_entailed
#print axioms KCore.TieE6ModArray.cons_entailed
#print axioms KCore.TieE6ModArray.idem_refuted
#print axioms KCore.TieE6ModArray.lib166
#print axioms KCore.TieE6ModArray.lib166_at_values
