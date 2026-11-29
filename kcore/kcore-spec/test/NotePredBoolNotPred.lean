/-
  This proof uses the literal-equality mutant for the raw compiled requires.
  The tie (C14) of the reading `predicateAtBool` on its construct fixture e3-ml-req-not-pred:
  `rule <k> go(X) => done ... </k> requires #Not({X #Equals 0})` beside
  `rule <k> go(_) => other ... </k> [priority(60)]`: a `requires` that is a predicate at sort Bool,
  equated with `true`, read as the `requires` false. The text is
  `f2-examples/e3-ml-req-not-pred.kompile.kore`. Run from the package root:
  `lake env lean -j1 test/NotePredBoolNotPred.lean`. Every statement is on the literal `defn`, for every
  interpretation H; nothing reads `Parse.parse` or `emit`.

  Layer 1. `wf_defn`, `coreOK` (kernel); `defs_attrsAgree`; `account`: the function equations,
  the constructor sentences and the two rule sentences are sentences of the user module, apart,
  with the count of the rest.

  Layer 2. Function equations (the sort predicates'): Γ's items pattern for pattern (`shape`),
  entailed for every H (`fns_entailed`). Constructor sentences: `cons_entailed`.
  The rules. Sentence 158 (priority 60), class *weaker*: Γ's item is the sentence with the
  negation of rule 0's left side and `⌈r⌉` more on its left side (`rule_text1`, `left1`).
  Sentence 157: the sentence's `requires` is
  `\equals{Bool, C}(\not{Bool}(\equals{Int, Bool}(X, 0)), true)` and Γ's item's is
  `\equals{Bool, C}(false, true)` (`rule_text0`: the sentence is the item of the text's left side
  at the table of Γ's axiom, kernel).
  - Γ's items from the text (`rule_from_text_aux`, W1): the premises are the rule's sentence, two
    other sentences of the text (`ruleAux`: 138, `INT-KORE.eq-int-true-left`, and 147,
    `INT-KORE.eq-int-false-rigth`), one item of the text's signature that `ΓSig` lacks
    (`ruleSigAux`, `ruleSigAux_text`: Int has an element) and `ΓSig`; no item of `ΓDomains`. The two
    sentences at an element of Int state that `false` and `true` do not hold of the same elements
    of Bool (`BoolLitsApartText.lits_apart`), so Γ's left side of rule 0 holds nothing
    (`left0_empty`) and its item holds whatever sentence 157 says: the statement names sentence
    157 and does not use what it states. Rule 1's item follows from sentence 158 alone (`left1`).
  - What ties sentence 157 is the other direction, that its left side is empty too. It is, at
    every valuation and not only at values (`ltext0_empty`): the `\not` at Bool of an `\equals` into Bool is all of Bool or none of it, whatever the operands are (`notEqBool_const`), and neither is `{true}`. So Γ entails the
    sentence for every H (`rule157_entailed`), and at values in particular (`rule157_at_values`):
    on this text the item and the sentence both hold in every model of Γ, each with an empty left
    side. This direction is over Γ, whose `ΓDomains` gives `false` and `true` as two elements of
    Bool.
  `consistent` for every H.

  The expectation (C7 form (a), through the reading; family the priority premise), from `Pre H`
  (the function equations as written, Γ's rule items, the families; it has a model,
  `pre_model`): `not_pred_other`: `go(1)` steps to `other`.
-/
import KcoreTests.LiteralRequires
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

deriving instance DecidableEq for KoreAML.SortDecl

namespace KCore.NotePredBoolNotPred

open KCore ML Faithful KoreAML

kore_term kore from "f2-examples/e3-ml-req-not-pred.kompile.kore"
literal_requires_definition defn from "f2-examples/e3-ml-req-not-pred.kompile.kore"
user_axioms U from "f2-examples/e3-ml-req-not-pred.kompile.kore" module "E3-ML-REQ-NOT-PRED"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

/-- No parameter of the definition is an open generator. -/
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

/-- The axioms of the user module, in text order. -/
noncomputable def userAxioms : List AxiomDecl := kore.axiomDecls.filter (·.module == "E3-ML-REQ-NOT-PRED")

theorem userAxioms_eq : userAxioms = U.all := by kernel_rfl

/-- `tr s`: the item `Theory.ofDefinition kore` holds for the sentence. -/
noncomputable def trS (ad : AxiomDecl) : Item := trAxiom kore.symbolDecls kore.aliasNames ad

theorem trS_is_text : (Theory.ofDefinition kore).axioms = kore.axiomDecls.map trS := rfl

/-! ## Layer 1 -/

theorem wf_defn : wf defn = true := by decide_cheap
theorem coreOK : c.coreOK = true := by decide_cheap
theorem coreOKH (H : HookParams) : (cH H).coreOK = true := (Semantics.coreOK_withHooks c H).trans coreOK

/-- The attributes of the text agree with `defn` (`attrsAgree`). -/
theorem defs_attrsAgree : attrsAgree kore defn = true := by decide +kernel

/-! ## The function equations -/

/-- The text sentences of Γ's equations, in `fnItems`'s order (`TiePair.fnTextOf`). -/
noncomputable def fnText : List AxiomDecl := TiePair.fnTextOf c U.all

theorem fnText_index : fnText.map (·.index) = [231, 239, 238, 237, 236, 243, 242, 245, 244, 241, 240, 218, 217, 230, 229, 226, 225, 228, 227, 233, 232, 235, 234, 222, 221, 224, 223, 220, 219] := by
  decide +kernel

/-- The function equations as written. -/
noncomputable def textPats : List P := fnText.map (trS · |>.pat)

/-- **Each of Γ's equations is the translation of its text sentence** (kernel). -/
theorem shape : TiePair.shapeB (TiePair.gammaPats c) textPats = true := by decide +kernel

theorem shapeH (H : HookParams) : TiePair.shapeB (TiePair.gammaPats (cH H)) textPats = true := by
  rw [TiePair.gammaPats_withHooks]; exact shape

/-- **E for every function equation**: Γ entails each, for every H. -/
theorem fns_entailed (H : HookParams) : ∀ ad ∈ fnText, Γ (cH H) ⊧ (trS ad).pat :=
  fun _ had => TiePair.entailed (shapeH H) _ (List.mem_map_of_mem had)

/-! ## The constructor sentences -/

noncomputable def consText : List AxiomDecl := U.all.filter fun ad => tieConsB c ad.ax

theorem cons_trS : consText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by
  decide +kernel

/-- **E for the constructor sentences**: Γ entails each, for every H. -/
theorem cons_entailed (H : HookParams) : ∀ ad ∈ consText, Γ (cH H) ⊧ (trS ad).pat := by
  intro ad had M _ I hI
  rw [of_decide_eq_true (List.all_eq_true.mp cons_trS ad had)]
  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)
  exact tieCons_entailed (c := cH H) (a := ad.ax)
    ((tieConsB_withHooks c H ad.ax).trans (List.mem_filter.mp had).2) ad.index ad.module hI

/-! ## The rules (sentences 157 and 158): W1 -/

noncomputable def r0 : Rule := c.rules[0]'(by decide +kernel)

/-- Γ's axiom of rule 0. -/
noncomputable def p0 : Kore.Pattern := prioRuleK c r0

/-- Its parts `\rewrites{C}(L', r)`. -/
noncomputable def q0 : Kore.KSort × Kore.Pattern × Kore.Pattern :=
  (TieRuleLhs.rwParts p0).getD (KoreAML.R, .top KoreAML.R, .top KoreAML.R)

kernel_rfl q0_eq : TieRuleLhs.rwParts p0 = some q0

/-- The context of its left side's term around the argument of `c`, and the argument. -/
noncomputable def cut0 : KoreCutCtx × Kore.Pattern :=
  (TieRuleLhs.cutAt [0, 0, 0, 0, 0] (TieRuleLhs.andHead q0.2.1)).getD (.hole, .top KoreAML.R)

noncomputable def r1 : Rule := c.rules[1]'(by decide +kernel)

/-- Γ's axiom of rule 1. -/
noncomputable def p1 : Kore.Pattern := prioRuleK c r1

/-- Its parts `\rewrites{C}(L', r)`. -/
noncomputable def q1 : Kore.KSort × Kore.Pattern × Kore.Pattern :=
  (TieRuleLhs.rwParts p1).getD (KoreAML.R, .top KoreAML.R, .top KoreAML.R)

kernel_rfl q1_eq : TieRuleLhs.rwParts p1 = some q1

/-- The context of its left side's term around the argument of `c`, and the argument. -/
noncomputable def cut1 : KoreCutCtx × Kore.Pattern :=
  (TieRuleLhs.cutAt [0, 0, 0, 0, 0] (TieRuleLhs.andHead q1.2.1)).getD (.hole, .top KoreAML.R)

theorem ruleItems_eq : ruleItems c = [trAxiom [] [] ⟨0, "kernel", ⟨[], p0, []⟩⟩, trAxiom [] [] ⟨0, "kernel", ⟨[], p1, []⟩⟩] := by kernel_rfl

theorem names : c.symName 385 = "Lbldone" ∧ c.symName 386 = "Lblgo" ∧ c.symName 387 = "Lblother" ∧ c.sortName 32 = "Exp" := by
  decide +kernel

/-- The variable of rule 0 at the argument of `go`. -/
noncomputable def x0 : Kore.EVar := (TieRuleLhs.evarOf cut0.2).getD (KoreAML.evar "X" KoreAML.R)

theorem x0_sort : x0.sort = KoreAML.srt "Int" := by decide +kernel

-- Γ's left side of rule 0: the term, the `requires` false, then `⌈r⌉`.
kernel_rfl l0_eq : q0.2.1 = .and q0.1 (TieRuleLhs.andHead q0.2.1 :: TieRhs.ensFalse q0.1 :: (TieRuleLhs.andTail q0.2.1).drop 1)

/-- The left side of rule 0 as the text writes it: the `requires` is the predicate
`\not{SortBool{}}(\equals{SortInt{}, SortBool{}}(V0, 0))`, equated with `true`, and
no conjunct follows. -/
noncomputable def Ltext0 : Kore.Pattern :=
  .and q0.1 [TieRuleLhs.andHead q0.2.1,
    .equals (KoreAML.srt "Bool") q0.1
      (.not (KoreAML.srt "Bool")
        (.equals (KoreAML.srt "Int") (KoreAML.srt "Bool") (.var (.evar x0)) (.dv (KoreAML.srt "Int") "0")))
      (.dv (KoreAML.srt "Bool") "true")]

noncomputable def fT0 : List VarKey := (freeOf [] (.rewrites q0.1 Ltext0 q0.2.2)).eraseDups

-- Γ's left side of rule 1: the term, `\top`, then the negation of rule 0's left side and `⌈r⌉`.
kernel_rfl l1_eq : q1.2.1 = .and q1.1 (TieRuleLhs.andHead q1.2.1 :: .top q1.1 :: (TieRuleLhs.andTail q1.2.1).drop 1)

theorem l1_more : ((TieRuleLhs.andTail q1.2.1).drop 1).length = 2 := by decide +kernel

/-- The left side of rule 1 as the text writes it: no conjunct follows `\top`. -/
noncomputable def Ltext1 : Kore.Pattern := .and q1.1 [TieRuleLhs.andHead q1.2.1, .top q1.1]

noncomputable def fT1 : List VarKey := (freeOf [] (.rewrites q1.1 Ltext1 q1.2.2)).eraseDups

/-- **Each rule sentence is the item of `\rewrites{C}(Ltext, r)` at the table of Γ's axiom**
(kernel). -/
theorem rule_text0 : TiePair.renSeq (TieRuleLhs.itemAt (tableOf [] p0) fT0 q0.1 Ltext0 q0.2.2) [] = some (trS U.ax157).pat := by
  decide +kernel
theorem fT_free0 : fT0.all (fun k => (freeOf [] p0).eraseDups.contains k) = true := by decide +kernel
theorem rule_text1 : TiePair.renSeq (TieRuleLhs.itemAt (tableOf [] p1) fT1 q1.1 Ltext1 q1.2.2) [] = some (trS U.ax158).pat := by
  decide +kernel
theorem fT_free1 : fT1.all (fun k => (freeOf [] p1).eraseDups.contains k) = true := by decide +kernel

kernel_rfl C_eq : q0.1 = KoreAML.srt "GeneratedTopCell"
theorem top_name (H : HookParams) : (cH H).sortName topCellSort = "GeneratedTopCell" :=
  (by decide +kernel : c.sortName topCellSort = "GeneratedTopCell")
theorem sortOf_false (H : HookParams) : (cH H).sortOf (KCore.bool false) = some Srt.bool := by
  rw [Semantics.sortOf_withHooks _ _ noRaw]; decide +kernel
theorem sortOf_true (H : HookParams) : (cH H).sortOf (KCore.bool true) = some Srt.bool := by
  rw [Semantics.sortOf_withHooks _ _ noRaw]; decide +kernel
theorem den_false (H : HookParams) : den (cH H) (KCore.bool false) = KoreAML.sym (.dv "false") ⬝ KoreAML.sym (.sort "SortBool") := by
  show den c (KCore.bool false) = _; decide +kernel
theorem den_true (H : HookParams) : den (cH H) (KCore.bool true) = KoreAML.sym (.dv "true") ⬝ KoreAML.sym (.sort "SortBool") := by
  show den c (KCore.bool true) = _; decide +kernel

/-! ## The text's Bool literals

Two sentences of the text, with Int's sort declaration, state that `false` and `true` do not hold
of the same elements of Bool: `INT-KORE.eq-int-true-left` (sentence 138),
`{K1 ==Int K2 #Equals true} = {K1 #Equals K2}`, and `INT-KORE.eq-int-false-rigth` (sentence 147),
`{false #Equals K1 ==Int K2} = #Not({K1 #Equals K2})`, both over element variables `K1`, `K2` of
Int and with no condition. At an element `n` of Int given to both variables the first makes
`n ==Int n` and `true` hold of the same elements of Bool and the second makes `false` and
`n ==Int n` not do so. Nothing here reads a hook's graph or a value item of `ΓDomains`. -/

namespace BoolLitsApartText

def Q0v : Kore.SortVar := ⟨⟨⟨"Q0"⟩⟩⟩
def Q0 : Kore.KSort := .var Q0v
def k1 : Kore.Pattern := KoreAML.ev "VarK1" (KoreAML.srt "Int")
def k2 : Kore.Pattern := KoreAML.ev "VarK2" (KoreAML.srt "Int")
def eqKK : Kore.Pattern := .app ⟨⟨"Lbl'UndsEqlsEqls'Int'Unds'"⟩⟩ [] [k1, k2]

def eqIntTrueLeft : Kore.Pattern :=
  .implies KoreAML.R (.top KoreAML.R) (.equals Q0 KoreAML.R
    (.equals (KoreAML.srt "Bool") Q0 eqKK (.dv (KoreAML.srt "Bool") "true"))
    (.and Q0 [.equals (KoreAML.srt "Int") Q0 k1 k2, .top Q0]))

def eqIntFalseRight : Kore.Pattern :=
  .implies KoreAML.R (.top KoreAML.R) (.equals Q0 KoreAML.R
    (.equals (KoreAML.srt "Bool") Q0 (.dv (KoreAML.srt "Bool") "false") eqKK)
    (.and Q0 [.not Q0 (.equals (KoreAML.srt "Int") Q0 k1 k2), .top Q0]))

def axOf (p : Kore.Pattern) : AxiomDecl := ⟨0, "kernel", ⟨[KoreAML.Rv, Q0v], p, []⟩⟩

def tbl : VarTable := [.sortVar "R", .sortVar "Q0", .evar "VarK1" (KoreAML.srt "Int"), .evar "VarK2" (KoreAML.srt "Int")]

theorem tbl1 : tableOf [KoreAML.Rv, Q0v] eqIntTrueLeft = tbl := by decide +kernel
theorem tbl3 : tableOf [KoreAML.Rv, Q0v] eqIntFalseRight = tbl := by decide +kernel
theorem free1 : ([KoreAML.Rv, Q0v].map sortVarKey ++ freeOf [] eqIntTrueLeft).eraseDups = tbl := by decide +kernel
theorem free3 : ([KoreAML.Rv, Q0v].map sortVarKey ++ freeOf [] eqIntFalseRight).eraseDups = tbl := by decide +kernel

def appP : P := sym (.symbol "Lbl'UndsEqlsEqls'Int'Unds'") ⬝ .evar ⟨3⟩ ⬝ .evar ⟨4⟩
def litP (l : String) : P := sym (.dv l) ⬝ sym (.sort "SortBool")
def intEq : P := sEquals (sym (.sort "SortInt")) (.evar ⟨2⟩) (.evar ⟨3⟩) (.evar ⟨4⟩)

theorem tr1 : tr ⟨tbl, []⟩ eqIntTrueLeft = sImp (.evar ⟨1⟩) (sTop (.evar ⟨1⟩)) (sEquals (.evar ⟨2⟩) (.evar ⟨1⟩)
    (sEquals (sym (.sort "SortBool")) (.evar ⟨2⟩) appP (litP "true")) (sAnd intEq (sTop (.evar ⟨2⟩)))) := by decide +kernel
theorem tr3 : tr ⟨tbl, []⟩ eqIntFalseRight = sImp (.evar ⟨1⟩) (sTop (.evar ⟨1⟩)) (sEquals (.evar ⟨2⟩) (.evar ⟨1⟩)
    (sEquals (sym (.sort "SortBool")) (.evar ⟨2⟩) (litP "false") appP) (sAnd (sNot (.evar ⟨2⟩) intEq) (sTop (.evar ⟨2⟩)))) := by decide +kernel

section
variable {M : Type} {I : Interpretation KoreAML.Sym M}

theorem lit_congr (l : String) (e e' : Valuation M) (a : M) :
    (litP l).interpret I e a ↔ (litP l).interpret I e' a := by
  unfold litP; simp only [interp_app, interp_sym]

theorem trSortR : trSort tbl KoreAML.R = .evar ⟨1⟩ := by decide +kernel

/-- The valuation of the two sentences' variables: both sort variables at `σ`, both element
variables at `n`. -/
def valAt (σ n : M) : Valuation M := ⟨fun i => if i = ⟨1⟩ ∨ i = ⟨2⟩ then σ else n, fun _ _ => False⟩

theorem guards_at (hD : DefOK I) {σI n : M} (hI : ∀ a, I.evalSymb (.sort "SortInt") a ↔ a = σI) (hσI : IsSort I σI)
    (hn : Inh I σI n) : ∀ k ∈ tbl, ∀ m, (guardOf tbl k).interpret I (valAt σI n) m := by
  intro k hk m
  simp only [tbl, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [interp_guard_sortVar hD]; exact hσI
  · rw [interp_guard_sortVar hD]; exact hσI
  · rw [interp_guard_evar hD, trSort_srt, show tbl.ev (.evar "VarK1" (KoreAML.srt "Int")) = ⟨3⟩ from by decide +kernel]
    exact (interp_inhOf_of (S := sym (.sort ("Sort" ++ "Int"))) hI).mpr hn
  · rw [interp_guard_evar hD, trSort_srt, show tbl.ev (.evar "VarK2" (KoreAML.srt "Int")) = ⟨4⟩ from by decide +kernel]
    exact (interp_inhOf_of (S := sym (.sort ("Sort" ++ "Int"))) hI).mpr hn

/-- **`false` and `true` do not hold of the same elements of Bool**, in a model of definedness
and `⌈_⌉`'s definition in which Bool and Int are sorts, Int has an element, and the two sentences
hold. -/
theorem lits_apart [Inhabited M] (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) {σB σI n : M}
    (hB : ∀ a, I.evalSymb (.sort "SortBool") a ↔ a = σB) (hσB : IsSort I σB)
    (hI : ∀ a, I.evalSymb (.sort "SortInt") a ↔ a = σI) (hσI : IsSort I σI) (hn : Inh I σI n)
    (h1 : I ⊧ᴵ (trAxiom [] [] (axOf eqIntTrueLeft)).pat) (h3 : I ⊧ᴵ (trAxiom [] [] (axOf eqIntFalseRight)).pat)
    (e : Valuation M) :
    ¬ ∀ a, Inh I σB a → ((litP "false").interpret I e a ↔ (litP "true").interpret I e a) := by
  intro h
  have hS1 : ∀ a, (Pattern.evar (⟨1⟩ : EVar) : P).interpret I (valAt σI n) a ↔ a = σI := fun a => by
    rw [interp_evar]; rfl
  have hS2 : ∀ a, (Pattern.evar (⟨2⟩ : EVar) : P).interpret I (valAt σI n) a ↔ a = σI := fun a => by
    rw [interp_evar]; rfl
  have hSB : ∀ a, (sym (.sort "SortBool") : P).interpret I (valAt σI n) a ↔ a = σB := hB
  have hSI : ∀ a, (sym (.sort "SortInt") : P).interpret I (valAt σI n) a ↔ a = σI := hI
  have hint : intEq.interpret I (valAt σI n) n := by
    unfold intEq
    rw [interp_sEquals hD hc hSI hS2 hσI hσI]
    exact ⟨hn, fun a _ => Iff.rfl⟩
  have a1 := (trAxiom_at hD h1 (valAt σI n) (by rw [show (axOf eqIntTrueLeft).ax.sortVars = [KoreAML.Rv, Q0v] from rfl, show (axOf eqIntTrueLeft).ax.pattern = eqIntTrueLeft from rfl, free1, tbl1]; exact guards_at hD hI hσI hn) n)
  have a3 := (trAxiom_at hD h3 (valAt σI n) (by rw [show (axOf eqIntFalseRight).ax.sortVars = [KoreAML.Rv, Q0v] from rfl, show (axOf eqIntFalseRight).ax.pattern = eqIntFalseRight from rfl, free3, tbl3]; exact guards_at hD hI hσI hn) n)
  change (tr ⟨tableOf [KoreAML.Rv, Q0v] eqIntTrueLeft, []⟩ eqIntTrueLeft).interpret I _ n ↔
    (inhOf (trSort (tableOf [KoreAML.Rv, Q0v] eqIntTrueLeft) KoreAML.R)).interpret I _ n at a1
  change (tr ⟨tableOf [KoreAML.Rv, Q0v] eqIntFalseRight, []⟩ eqIntFalseRight).interpret I _ n ↔
    (inhOf (trSort (tableOf [KoreAML.Rv, Q0v] eqIntFalseRight) KoreAML.R)).interpret I _ n at a3
  have htop1 : (sTop (.evar ⟨1⟩) : P).interpret I (valAt σI n) n :=
    (interp_sTop hD (by rfl) n).mpr ((interp_inhOf_of hS1).mpr hn)
  have htop2 : (sTop (.evar ⟨2⟩) : P).interpret I (valAt σI n) n :=
    (interp_sTop hD (by rfl) n).mpr ((interp_inhOf_of hS2).mpr hn)
  rw [tbl1, tr1, trSortR, interp_sImp, interp_inhOf_of hS1, interp_sEquals hD hc hS2 hS1 hσI hσI] at a1
  rw [tbl3, tr3, trSortR, interp_sImp, interp_inhOf_of hS1, interp_sEquals hD hc hS2 hS1 hσI hσI] at a3
  have b1 := ((a1.mpr hn).2 htop1).2 n hn
  have b3 := ((a3.mpr hn).2 htop1).2 n hn
  rw [interp_sEquals hD hc hSB hS2 hσB hσI, interp_sAnd] at b1 b3
  have c1 := (b1.mpr ⟨hint, htop2⟩).2
  refine (interp_sNot.mp (b3.mp ⟨hn, fun a ha => ?_⟩).1).1 hint
  exact ((lit_congr "false" _ e a).trans (h a ha)).trans ((lit_congr "true" e _ a).trans (c1 a ha).symm)

end

end BoolLitsApartText

/-- Sentence 138 is `INT-KORE.eq-int-true-left` as `BoolLitsApartText` writes it (kernel). -/
theorem ax138_eq : (trS U.ax138).pat = (trAxiom [] [] (BoolLitsApartText.axOf BoolLitsApartText.eqIntTrueLeft)).pat := by
  decide +kernel
/-- Sentence 147 is `INT-KORE.eq-int-false-rigth` as `BoolLitsApartText` writes it (kernel). -/
theorem ax147_eq : (trS U.ax147).pat = (trAxiom [] [] (BoolLitsApartText.axOf BoolLitsApartText.eqIntFalseRight)).pat := by
  decide +kernel

/-- The rule sentences. -/
noncomputable def ruleText : List AxiomDecl := [U.ax157, U.ax158]

/-- The other sentences of the text the statement reads: 138 and 147. -/
noncomputable def ruleAux : List AxiomDecl := [U.ax138, U.ax147]

/-- The item of the text's signature the statement reads, which `ΓSig` does not hold: Int has an
element (G-nonempty of the declaration `hooked-sort SortInt{}`). -/
def ruleSigAux : List Item := [nonemptyItem ⟨"SortInt", [], true⟩]

theorem intDecl_mem : (⟨"SortInt", [], true⟩ : SortDecl) ∈ kore.sortDecls := by decide +kernel

/-- Each item of `ruleSigAux` is an item of the signature of the text's theory. -/
theorem ruleSigAux_text : ∀ it ∈ ruleSigAux, it ∈ (Theory.ofDefinition kore).signature := by
  intro it hit
  rw [List.mem_singleton.mp hit]
  simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, intDecl_mem, rfl⟩)))))

theorem int_name (H : HookParams) : (cH H).sortName Srt.int = "Int" := by
  show c.sortName Srt.int = _; decide +kernel

/-- **Γ's left side of rule 0 holds nothing** in a model of definedness and the signature in which
Int has an element and sentences 138 and 147 hold: its `requires` is `false = true`, and there
`false` and `true` do not hold of the same elements of Bool (`BoolLitsApartText.lits_apart`). -/
theorem left0_empty (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (hSig : I ⊧ᴵP ΓSig (cH H)) (hN : I ⊧ᴵ (nonemptyItem ⟨"SortInt", [], true⟩).pat)
    (h1 : I ⊧ᴵ (trS U.ax138).pat) (h3 : I ⊧ᴵ (trS U.ax147).pat) (e : Valuation M) (a : M) :
    ¬ (tr ⟨tableOf [] p0, []⟩ q0.2.1).interpret I e a := by
  intro h
  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)
  have hc : I ⊧ᴵ ceilDefItem.pat := hSig _ (Or.inl (Or.inl ⟨_, sig_ceilDef (c := cH H), rfl⟩))
  obtain ⟨σ, hσ1, hσ2⟩ := TieRhs.sortSing_sig hD hSig (top_numbered (c := cH H))
  rw [top_name] at hσ1
  obtain ⟨σI, hσI1, hσI2⟩ := TieRhs.sortSing_sig hD hSig
    (Nat.lt_of_lt_of_le (by decide : Srt.int < nRegSorts) (Nat.le_add_right _ _) : Srt.int < nRegSorts + (cH H).sortNames.length)
  rw [int_name] at hσI1
  obtain ⟨σB, hσB1, hσB2⟩ := TieRhs.sortSing_sig hD hSig (bool_numbered (c := cH H))
  rw [sortName_bool (c := cH H) (by decide +kernel : "Bool" ∉ c.sortNames)] at hσB1
  obtain ⟨n, hn⟩ := nonempty_of hD hN (e := e)
  have hn' : Inh I σI n := (interp_inhOf_of (S := sym (.sort "SortInt")) hσI1).mp hn
  rw [l0_eq, interp_and (List.cons_ne_nil _ _)] at h
  have h0 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hT : tr ⟨tableOf [] p0, []⟩ (TieRhs.ensFalse q0.1) =
      sEquals (sym (.sort "SortBool")) (trSort (tableOf [] p0) q0.1)
        (BoolLitsApartText.litP "false") (BoolLitsApartText.litP "true") := by
    unfold TieRhs.ensFalse; rw [tr, tr, tr, trSort_srt]; rfl
  rw [hT, interp_sEquals hD hc (show ∀ a, (sym (.sort "SortBool") : P).interpret I e a ↔ a = σB from hσB1) (by rw [C_eq, trSort_srt]; exact hσ1) hσB2 hσ2] at h0
  rw [ax138_eq] at h1
  rw [ax147_eq] at h3
  exact BoolLitsApartText.lits_apart hD hc hσB1 hσB2 hσI1 hσI2 hn' h1 h3 e h0.2

/-- Every element of Γ's left side of rule 1 is an element of the text's left side: the text's
conjuncts are Γ's first two. -/
theorem left1 {M : Type} {I : Interpretation KoreAML.Sym M} (e : Valuation M) (a : M)
    (h : (tr ⟨tableOf [] p1, []⟩ q1.2.1).interpret I e a) : (tr ⟨tableOf [] p1, []⟩ Ltext1).interpret I e a := by
  rw [l1_eq, interp_and (List.cons_ne_nil _ _)] at h
  unfold Ltext1
  rw [interp_and (List.cons_ne_nil _ _)]
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h _ (List.mem_cons_self ..)
  · rw [List.mem_singleton.mp hp]; exact h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- **W1 for the rules, and the converse for `ruleItems`**, from the text: each of Γ's two rule
items is a consequence of its sentence with sentences 138 and 147, Int's G-nonempty item and the
signature, for every H. No item of `ΓDomains` is among the premises. Rule 1's item is sentence 158
with two conjuncts more on its left side (`left1`, which reads no other premise). Rule 0's item
holds in every model of the premises whatever sentence 157 says: its left side is empty there
(`left0_empty`). -/
theorem rule_from_text_aux (H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText,
    TiePair.Texts ((trS ad).pat :: (ruleAux.map (fun a => (trS a).pat) ++ ruleSigAux.map (·.pat))) ∪ ΓSig (cH H) ⊧ it.pat := by
  intro it hit
  rw [TiePair.ruleItems_withHooks, ruleItems_eq] at hit
  rcases List.mem_cons.mp hit with rfl | hit
  · refine ⟨U.ax157, List.mem_cons_self .., ?_⟩
    intro M _ I hI
    have hD : DefOK I := TiePair.defOK_texts fun φ hφ => hI φ (Or.inl hφ)
    have hSig : I ⊧ᴵP ΓSig (cH H) := fun φ hφ => hI φ (Or.inr hφ)
    exact TieRuleLhs.rule_w1 hD q0_eq rule_text0 fT_free0
      (hI _ (Or.inl (Or.inl (List.mem_cons_self ..))))
      fun e _ _ a ha => absurd ha (left0_empty H hD hSig
        (hI _ (Or.inl (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
        (hI _ (Or.inl (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
        (hI _ (Or.inl (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
        e a)
  · rw [List.mem_singleton.mp hit]
    refine ⟨U.ax158, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    intro M _ I hI
    have hD : DefOK I := TiePair.defOK_texts fun φ hφ => hI φ (Or.inl hφ)
    exact TieRuleLhs.rule_w1 hD q1_eq rule_text1 fT_free1
      (hI _ (Or.inl (Or.inl (List.mem_cons_self ..))))
      fun e _ _ a ha => left1 e a ha

/-! ## Sentence 157 (entailed, for every H) -/

/-- Sentence 157 is the item of the text's left side at the table of Γ's axiom. -/
theorem trS157 : (trS U.ax157).pat = TieRuleLhs.itemAt (tableOf [] p0) fT0 q0.1 Ltext0 q0.2.2 := by
  have h := rule_text0
  simp only [TiePair.renSeq, Option.some.injEq] at h
  exact h.symm

section
variable {M : Type} {I : Interpretation KoreAML.Sym M}

/-- **`\not{SortBool{}}(\equals{S, SortBool{}}(p, q))` is all of Bool or none of it**, whatever `p`
and `q` are: the `\equals` is all of Bool or none of it, and the `\not` is the part of Bool outside
it. -/
theorem notEqBool_const [Inhabited M] (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) {t : VarTable} {S : Kore.KSort} {σS σB : M}
    {e : Valuation M} (hS : ∀ a, (trSort t S).interpret I e a ↔ a = σS) (hσS : IsSort I σS)
    (hSB : ∀ a, (trSort t (KoreAML.srt "Bool")).interpret I e a ↔ a = σB) (hσB : IsSort I σB) (p q : Kore.Pattern)
    (x y : M) (hx : Inh I σB x) (hy : Inh I σB y) :
    (tr ⟨t, []⟩ (.not (KoreAML.srt "Bool") (.equals S (KoreAML.srt "Bool") p q))).interpret I e x ↔
      (tr ⟨t, []⟩ (.not (KoreAML.srt "Bool") (.equals S (KoreAML.srt "Bool") p q))).interpret I e y := by
  have hT : tr ⟨t, []⟩ (.not (KoreAML.srt "Bool") (.equals S (KoreAML.srt "Bool") p q)) =
      sNot (trSort t (KoreAML.srt "Bool"))
        (sEquals (trSort t S) (trSort t (KoreAML.srt "Bool")) (tr ⟨t, []⟩ p) (tr ⟨t, []⟩ q)) := by rw [tr, tr]
  rw [hT, interp_sNot, interp_sNot, interp_sEquals hD hc hS hSB hσS hσB, interp_sEquals hD hc hS hSB hσS hσB]
  exact ⟨fun h => ⟨fun h' => h.1 ⟨hx, h'.2⟩, (interp_inhOf_of hSB).mpr hy⟩,
    fun h => ⟨fun h' => h.1 ⟨hy, h'.2⟩, (interp_inhOf_of hSB).mpr hx⟩⟩

end

/-- **The text's left side holds nothing**, at every valuation, in a model of definedness, the
signature and the domains: the `\not` at Bool of an `\equals` into Bool is all of Bool or none of
it (`notEqBool_const`, whatever the operands are; `X` is not given a value and no hook's graph is
read), so it holds the same of `false` and of `true`, two elements of Bool, and is not `{true}`
(`TieReqBool.eqTrue_empty`). -/
theorem ltext0_empty (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (hSig : I ⊧ᴵP ΓSig (cH H)) (hDom : I ⊧ᴵP ΓDomains (cH H)) (e : Valuation M) (a : M) :
    ¬ (tr ⟨tableOf [] p0, []⟩ Ltext0).interpret I e a := by
  intro h
  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)
  have hc : I ⊧ᴵ ceilDefItem.pat := hSig _ (Or.inl (Or.inl ⟨_, sig_ceilDef (c := cH H), rfl⟩))
  obtain ⟨σI, hσI1, hσI2⟩ := TieRhs.sortSing_sig hD hSig
    (Nat.lt_of_lt_of_le (by decide : Srt.int < nRegSorts) (Nat.le_add_right _ _) : Srt.int < nRegSorts + (cH H).sortNames.length)
  rw [int_name] at hσI1
  obtain ⟨σ, hσ1, hσ2⟩ := TieRhs.sortSing_sig hD hSig (top_numbered (c := cH H))
  rw [top_name] at hσ1
  unfold Ltext0 at h
  rw [interp_and (List.cons_ne_nil _ _)] at h
  exact TieReqBool.eqTrue_empty hD hSig hDom (sortOf_false H) (sortOf_true H) (den_false H) (den_true H)
    (by rw [C_eq, trSort_srt]; exact hσ1) hσ2
    (fun _ hSB hσB x y hx hy => notEqBool_const hD hc (by rw [trSort_srt]; exact hσI1) hσI2 hSB hσB _ _ x y hx hy) a
    (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- **Γ entails sentence 157** (the reading's direction), for every H: its left side holds nothing
at any valuation (`ltext0_empty`), so the sentence holds in every model of Γ. -/
theorem rule157_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax157).pat := by
  intro M _ I hI e m
  rw [trS157]
  exact TieReqBool.ruleItem_of_empty (defOK hI)
    (ltext0_empty H (defOK hI) (fun φ hφ => sat_sig hI hφ) (fun φ hφ => sat_dom hI hφ) e) m

/-- **Sentence 157 is entailed at values** (`EntailsAtValues`), for every H: the instance of
`rule157_entailed` at the valuations that send its variables to values. -/
theorem rule157_at_values (H : HookParams) : EntailsAtValues (cH H) U.ax157 (trS U.ax157).pat :=
  fun _ _ _ hI e _ m => rule157_entailed H hI e m

/-! ## The account -/

noncomputable def tiedIdx : List Nat := fnText.map (·.index) ++ consText.map (·.index) ++ [157, 158]

/-- **The account**: the function equations, the constructor sentences and the rule sentences are
sentences of the user module, each once and none in two classes, with the sizes of the three
classes and of the rest (not tied here). -/
theorem account : tiedIdx.Nodup ∧ tiedIdx.all (fun i => (U.all.map (·.index)).contains i) = true ∧
    (U.all.map (·.index)).Nodup ∧
    (fnText.length, consText.length, [157, 158].length, U.all.length - tiedIdx.length) = (29, 32, 2, 202) := by decide +kernel

/-! ## The facts the deciders leave -/

theorem hok : c.ok = true := by decide +kernel
theorem hsr : c.srReady = true := by decide +kernel
theorem hmr : c.matchReady = true := by decide +kernel
theorem hokH (H : HookParams) : (cH H).ok = true := (Semantics.ok_withHooks c H).trans hok

def callOrder : List Nat := []

theorem term_named : c.rankObligations callOrder ++ c.decObligationsL = [] := by decide +kernel
theorem agree_named : c.agreeObligationsI = [] := by decide +kernel
theorem match_named : c.matchObligationsL = ([] : List (Nat × Nat)) := by decide +kernel
theorem total_named : c.totalObligationsRP callOrder [] = [] := by decide +kernel

theorem obl_nil (H : HookParams) : FnObligations (cH H) callOrder [] :=
  FnObligations.of_nil
    (by rw [Semantics.rankObligations_withHooks, Semantics.decObligationsL_withHooks]; exact term_named)
    ((Semantics.totalObligationsRP_withHooks _ H _ _).trans total_named)
    ((Det.Semantics.agreeObligationsI_withHooks _ H).trans agree_named)
    ((Det.Semantics.matchObligationsL_withHooks _ H).trans match_named)

theorem fnHypH (H : HookParams) : FnHyp (cH H) :=
  fnHyp_withHooks coreOK (Semantics.rightHeld_of_valued (by decide +kernel)) H ParamsTotal.nil (obl_nil H)

/-- **Γ with the step's closure has a model, for every H** (C14 closure (a)). -/
theorem consistent (H : HookParams) : Consistent (cH H) := consistent_of_fnHyp _ (coreOKH H) (fnHypH H)

/-! ## The expectations (C7 form (a)) -/

/-- **The premises of the derivations**: every function equation as written, Γ's rule items (the
reading of the rule sentences 157 and 158, each a consequence of its sentence with sentences 138 and 147, Int's G-nonempty item and `ΓSig` by `rule_from_text_aux`), and the families. -/
noncomputable abbrev Pre (H : HookParams) : Premises KoreAML.Sym := TiePair.Pre (cH H) textPats

/-- **`Pre` with the step's closure has a model, for every H.** -/
theorem pre_model (H : HookParams) :
    ∃ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP (Pre H ∪ Γstep (cH H)) :=
  TiePair.pre_model (shapeH H) (consistent H)

theorem readsConfined_c : c.readsConfined = false := by decide +kernel
theorem hrcH (H : HookParams) : (cH H).readsConfined = false := (Semantics.readsConfined_withHooks c H).trans readsConfined_c

/-- The configuration with `it` of sort Exp in the k cell and the counter at 0. -/
def cfg (it : GroundTerm) : GroundTerm :=
  .ctor topLabel [.ctor 383 [.ctor kseq [.inj 32 Srt.kitem it, .ctor dotk []]], .ctor counterLabel [.dv Srt.int (.int 0)]]

/-- A step the rules' check accepts on the data, as a consequence of `Pre H`: `⟦x⟧ → •⟦y⟧`. -/
theorem step_from {x y : Config c} (h : c.rules.any (fun r => Cert.checkStep c 50 r x.val y.val) = true) (H : HookParams) :
    Pre H ⊧ (den (cH H) x.val ⇒ KoreAML.sNext (den (cH H) y.val)) :=
  TiePair.cut (shapeH H) (sound_at_step _ (coreOKH H) (hrcH H) _ _ (TieRuleLhs.step_everyH hok hsr hmr noRaw h H))

theorem clausesFixed_c : c.clausesFixed = true := by decide +kernel
theorem agreeObligations_c : c.agreeObligations = [] := by decide +kernel
theorem asideFree_c : c.asideFree = true := by decide +kernel

/-- A configuration `stuckCheck` accepts on the data has no successor, as a consequence of `Pre H`
with the step's closure: `⟦x⟧ → ◦⊥`. -/
theorem stuck_from {x : Config c} (h : Cert.stuckCheck c 50 x.val = true) (H : HookParams) :
    (Pre H ∪ Γstep (cH H)) ⊧ (den (cH H) x.val ⇒ KoreAML.allNext (KoreAML.disjList (([] : List GroundTerm).map (den (cH H))))) :=
  TiePair.cutStep (shapeH H) (complete_at_step _ (coreOKH H) (hrcH H) (TieRuleLhs.cfgH noRaw x H)
    (stepDecided_of_fnHyp (coreOKH H) (fnHypH H) _) []
    fun y hy => absurd hy (TieRuleLhs.stuck_everyH hok hsr hmr noRaw clausesFixed_c agreeObligations_c asideFree_c h H y))

def Go1 : Config c := ⟨cfg (.ctor 386 [.dv Srt.int (.int 1)]), by decide +kernel⟩
def Other : Config c := ⟨cfg (.ctor 387 []), by decide +kernel⟩

/-- **`go(1)` steps to `other`, derived from `Pre`**, for every H. -/
theorem not_pred_other (H : HookParams) : Pre H ⊧ (den (cH H) Go1.val ⇒ KoreAML.sNext (den (cH H) Other.val)) :=
  step_from (x := Go1) (y := Other) (by decide +kernel) H

end KCore.NotePredBoolNotPred

#print axioms KCore.NotePredBoolNotPred.wf_defn
#print axioms KCore.NotePredBoolNotPred.defs_attrsAgree
#print axioms KCore.NotePredBoolNotPred.account
#print axioms KCore.NotePredBoolNotPred.shape
#print axioms KCore.NotePredBoolNotPred.fns_entailed
#print axioms KCore.NotePredBoolNotPred.cons_entailed
#print axioms KCore.NotePredBoolNotPred.rule_text0
#print axioms KCore.NotePredBoolNotPred.rule_text1
#print axioms KCore.NotePredBoolNotPred.left0_empty
#print axioms KCore.NotePredBoolNotPred.BoolLitsApartText.lits_apart
#print axioms KCore.NotePredBoolNotPred.ruleSigAux_text
#print axioms KCore.NotePredBoolNotPred.rule_from_text_aux
#print axioms KCore.NotePredBoolNotPred.ltext0_empty
#print axioms KCore.NotePredBoolNotPred.rule157_entailed
#print axioms KCore.NotePredBoolNotPred.rule157_at_values
#print axioms KCore.NotePredBoolNotPred.consistent
#print axioms KCore.NotePredBoolNotPred.pre_model
#print axioms KCore.NotePredBoolNotPred.not_pred_other
