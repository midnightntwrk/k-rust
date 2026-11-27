/-
  The rules of `f2-examples/e6-float-literals.kompile.kore` (construct fixture e6-float-literals,
  `test/TieE6FloatLiterals.lean` ties its other sentences) against their text sentences, for every
  interpretation H, on the literal `defn`. Nothing here reads `Parse.parse` or `emit`. Run from the
  package root: `lake env lean -j1 test/TieE6FloatLiteralsRules.lean`.

  The 27 rules, sentences 174 to 200 in the order of `c.rules`, are `<k> go(n) => l(F) ... </k>`, one
  per Float literal F the text writes (`rule_lits`). Γ's axiom of each writes F at the text of the
  datum the reader reads it as (`Lit.text`: significand, exponent and format, `pPxE`), and the
  translation sends each `\dv` string to a symbol of its own (`sym (.dv lit)`).
  - `rule_lits` (kernel): for each rule, the `\dv` literals of Γ's axiom and of its sentence, in
    order: the Int argument of `go`, the same on both sides, then the Float literal, once in the
    sentence's right side and twice in Γ's axiom (its right side, and `⌈r⌉` on its left side).
  - `rule189_tie` (kernel): rule 15, sentence 189 (`l(-Infinityp24x8)`), the one literal the text
    writes as Γ does: Γ's axiom is its sentence with the conjunct `⌈r⌉` more on the left side
    (`TieRulePair.ruleTextB`). `rule189_from_text` (W1, every H): Γ's item of rule 15 is a
    consequence of sentence 189 alone (`TieRulePair.rule_weaker`).
  - The other 26 rules (`litRowsApart`) use agreement of the spellings: Γ's item applies
    the symbol of the datum's text, the sentence that of the text's
    string (`lits_apart`), and no sentence of the text and no item of its signature relates two `\dv`
    symbols of Float (the signature's `\dv` items are arities). That the two strings denote one datum
    is the meaning of the Float literal (domains.md 1478-1490: a decimal rounded to the suffix's
    format, `Infinity` and `NaN` that format's infinity and NaN), which no sentence of the text
    states. `FloatLitDenotes I`: for each row, `\dv{SortFloat{}}(t)` and `\dv{SortFloat{}}(g)` have
    one interpretation at I.
  - `rules_flt_tie` (kernel): for each of the 26 rows, the sentence with `\dv{SortFloat{}}(t)`
    replaced by `\dv{SortFloat{}}(g)` (`sentFlt`) and Γ's axiom of the rule are a pair of
    `TieRulePair.ruleTextB`. `rules_from_text_flt` (every H): Γ's item of each of the 26 rules holds
    in every model of its sentence with definedness at which `FloatLitDenotes` holds (the
    replacement keeps the interpretation there, `interp_replFlt`; then `TieRulePair.rule_weaker`).
    For the five infinity rows, `rules_from_text_infinity` supplies this agreement from the
    hooked-sort convention in `Spec.specFull`. The forward matcher is exercised below on the fixture.
  - Sentence 151 of `f2-examples/e3-eq-exists-ml-in-or-float.kompile.kore` (namespace `InOrFloat`),
    `f(X) = X #Or (#Exists B:Float. (B #And {B #Equals X +Float 1.0}))`, writes the literal of row 0
    (`1.0`), and Γ's item 0 of that text writes the datum's text in its place. With the sentence's
    `\dv{SortFloat{}}("1.0")` replaced by Γ's string (`sent151`), Γ's item is the existential clause
    the reader gives for it (`text_shape151`, `gamma_shape151`, kernel; `iff151` over the signature's
    facts). Under `FloatLitDenotes`, for every H: Γ's item 0 holds in every model of the sentence
    with definedness and `ΓSig` (`ex_from_text151_flt`), and the sentence in every model of `Γ`
    (`ex_entailed151_flt`) and of `Γc` (`ex_entailed_c151_flt`).
  - What is shown of the hypothesis, and what is not. `floatLit_rows` (kernel): `Parse.floatLit?`
    reads the text's string of each of the 27 rows as a datum whose text (`Lit.text`) is Γ's string,
    and reads Γ's string as the same datum. `floatLitDenotes_sat`: `allFltI` (one element, every
    symbol and every application all of it) is a model of the 26 sentences with definedness at which
    `FloatLitDenotes` holds; that shows only that the hypothesis is consistent with the sentences, not
    that it holds anywhere Γ does. No model of Γ at which `FloatLitDenotes` holds is shown (a stated
    limit). `\dv` carries no sort, and Γ reads `\dv(t)` at every sort: `ΓSig` holds
    `dvArityItem t` for every string t (`sym (.dv t)` applied to a sort variable), and `ΓDomains`
    holds the values of KConfigVar and String whose text is t and their distinctness from the value
    whose text is Γ's string. A reading of the symbol `\dv(t)` that differs from the value model's
    changes those items, so a model needs the interpretation changed at the one application
    (`\dv(t)`, Float) and a proof that no other item of Γ reads that application; neither is here.
    `dv_read_elsewhere` (kernel) states the values and the distinctness that make that so. The
    value model itself reads `\dv{s}(lit)` as the data of s whose `Lit.text` is lit, where
    `\dv{SortFloat{}}(t)` is empty for the 26 strings t, so `FloatLitDenotes` fails there (argued, not
    kernel-checked).
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.TieE6FloatLiteralsRules

open KCore ML Faithful KoreAML

kore_term kore from "f2-examples/e6-float-literals.kompile.kore"
definition_of defn from "f2-examples/e6-float-literals.kompile.kore"
user_axioms U from "f2-examples/e6-float-literals.kompile.kore" module "E6-FLOAT-LITERALS"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

/-- `tr s`: the item `Theory.ofDefinition kore` holds for the sentence. -/
noncomputable def trS (ad : AxiomDecl) : Item := trAxiom kore.symbolDecls kore.aliasNames ad

theorem rules_len : c.rules.length = 27 := by decide +kernel

/-- Per rule, in the order of `c.rules`: its position, its sentence's index, the Int argument of
`go`, the Float literal as the text writes it, and as Γ's axiom writes it. -/
def litRows : List (Nat × Nat × String × String × String) :=
  [(0, 174, "1", "1.0", "10000000000000000000000000000000000000000000000000000e-52p53x11"),
   (1, 175, "10", "1.0f", "100000000000000000000000e-23p24x8"),
   (2, 176, "11", "1.0F", "100000000000000000000000e-23p24x8"),
   (3, 177, "12", "1.0d", "10000000000000000000000000000000000000000000000000000e-52p53x11"),
   (4, 178, "13", "1.0D", "10000000000000000000000000000000000000000000000000000e-52p53x11"),
   (5, 179, "14", "1.0p24x8", "100000000000000000000000e-23p24x8"),
   (6, 180, "15", "1.0P24X8", "100000000000000000000000e-23p24x8"),
   (7, 181, "16", "1.0p53x11", "10000000000000000000000000000000000000000000000000000e-52p53x11"),
   (8, 182, "17", ".5f", "500000000000000000000000e-24p24x8"),
   (9, 183, "18", "Infinity", "Infinityp53x11"),
   (10, 184, "19", "+Infinity", "Infinityp53x11"),
   (11, 185, "2", "1.", "10000000000000000000000000000000000000000000000000000e-52p53x11"),
   (12, 186, "20", "-Infinity", "-Infinityp53x11"),
   (13, 187, "21", "Infinityf", "Infinityp24x8"),
   (14, 188, "22", "-InfinityD", "-Infinityp53x11"),
   (15, 189, "23", "-Infinityp24x8", "-Infinityp24x8"),
   (16, 190, "24", "NaN", "NaNp53x11"),
   (17, 191, "25", "NaNf", "NaNp24x8"),
   (18, 192, "26", "NaNd", "NaNp53x11"),
   (19, 193, "27", "NaNP24X8", "NaNp24x8"),
   (20, 194, "3", "1e3", "10000000000000000000000000000000000000000000000e-43p53x11"),
   (21, 195, "4", "1.5e-3", "150000000000000003122502256758252769941464066505432128906250e-62p53x11"),
   (22, 196, "5", "1.5E+3", "1500000000000000000000000000000000000000000000e-42p53x11"),
   (23, 197, "6", "+1.5", "15000000000000000000000000000000000000000000000000000e-52p53x11"),
   (24, 198, "7", "-1.5", "-15000000000000000000000000000000000000000000000000000e-52p53x11"),
   (25, 199, "8", ".5", "50000000000000000000000000000000000000000000000000000e-53p53x11"),
   (26, 200, "9", ".5e2", "5000000000000000000000000000000000000000000000000e-47p53x11")]

/-- The sentence of the user module of an index. -/
noncomputable def sentAt (i : Nat) : Option AxiomDecl := U.all.find? (·.index == i)

/-- **The literals of each rule** (kernel): Γ's axiom of rule j holds the `\dv` literals `[n, g, g]`
and its sentence i the literals `[n, t]`, for each row `(j, i, n, t, g)` of `litRows`; the rows are
the 27 rules, and their sentences are the class rewrite rule of the tie. -/
theorem rule_lits : litRows.map (·.1) = List.range 27 ∧
    litRows.map (·.2.1) = (List.range 27).map (174 + ·) ∧
    litRows.all (fun (j, i, n, t, g) =>
      (c.rules[j]?.map fun r => KoreAML.dvLitsOf (prioRuleK c r)) == some [n, g, g] &&
      ((sentAt i).map fun ad => KoreAML.dvLitsOf ad.ax.pattern) == some [n, t]) = true := by
  decide +kernel

/-- **The rows whose two literals differ** (kernel): every rule but rule 15 (sentence 189). -/
theorem lits_apart : (litRows.filter fun (_, _, _, t, g) => t != g).map (·.2.1) =
    ((List.range 27).map (174 + ·)).erase 189 := by
  decide +kernel

/-- Rule 15, `<k> go(23) => l(-Infinityp24x8) ... </k>`. -/
noncomputable def rInf : Rule := c.rules[15]'(by decide +kernel)

/-- **Γ's axiom of rule 15 is sentence 189 with the conjunct `⌈r⌉` more on the left side**
(kernel). -/
theorem rule189_tie : TieRulePair.ruleTextB (trS U.ax189).pat (prioRuleK c rInf) = true := by decide +kernel

/-- **W1 for rule 15**: Γ's item of it is a consequence of sentence 189, for every H. -/
theorem rule189_from_text (H : HookParams) :
    ∀ it, (ruleItems (cH H))[15]? = some it → TiePair.Texts [(trS U.ax189).pat] ⊧ it.pat := by
  intro it hit
  rw [TiePair.ruleItems_withHooks] at hit
  unfold ruleItems at hit
  rw [List.getElem?_map, show c.rules[15]? = some rInf from List.getElem?_eq_getElem _] at hit
  cases hit
  exact fun {M} _ {I} hI =>
    TieRulePair.rule_weaker (TiePair.defOK_texts hI) rule189_tie (hI _ (Or.inl (List.mem_singleton_self _)))

/-! ## The other 26 rules, under `FloatLitDenotes` -/

/-- `\dv{SortFloat{}}(s)`, as the translation writes it. -/
def dvFloat (s : String) : P := KoreAML.sym (.dv s) ⬝ KoreAML.sym (.sort "SortFloat")

/-- **FloatLitDenotes I**: at `I`, for each row of `litRows`, the Float literal as the text writes
it and as Γ's axiom writes it (the text of the datum the reader reads it as) denote one element:
`\dv{SortFloat{}}(t)` and `\dv{SortFloat{}}(g)` have one interpretation at every valuation. It is
a condition on the interpretation that no sentence of the text states. -/
def FloatLitDenotes {M : Type} (I : Interpretation KoreAML.Sym M) : Prop :=
  ∀ row ∈ litRows, ∀ (e : Valuation M) (m : M),
    (dvFloat row.2.2.2.1).interpret I e m ↔ (dvFloat row.2.2.2.2).interpret I e m

/-- `p` with each occurrence of the pattern `a` replaced by `b`. -/
def replFlt (a b : P) : P → P
  | .evar x => if Pattern.evar x = a then b else .evar x
  | .svar X => if Pattern.svar X = a then b else .svar X
  | .bottom => if Pattern.bottom = a then b else .bottom
  | .symbol σ => if Pattern.symbol σ = a then b else .symbol σ
  | .application p q => if Pattern.application p q = a then b else .application (replFlt a b p) (replFlt a b q)
  | .implication p q => if Pattern.implication p q = a then b else .implication (replFlt a b p) (replFlt a b q)
  | .existential x p => if Pattern.existential x p = a then b else .existential x (replFlt a b p)
  | .mu X p => if Pattern.mu X p = a then b else .mu X (replFlt a b p)

/-- Replacing a pattern by one of the same interpretation at every valuation keeps the
interpretation. -/
theorem interp_replFlt {M : Type} {I : Interpretation KoreAML.Sym M} {a b : P}
    (hab : ∀ (e : Valuation M) (m : M), a.interpret I e m ↔ b.interpret I e m) :
    ∀ (p : P) (e : Valuation M) (m : M), (replFlt a b p).interpret I e m ↔ p.interpret I e m := by
  intro p
  induction p with
  | evar x =>
    intro e m; unfold replFlt; split
    · next h => subst h; exact (hab e m).symm
    · exact Iff.rfl
  | svar X =>
    intro e m; unfold replFlt; split
    · next h => subst h; exact (hab e m).symm
    · exact Iff.rfl
  | bottom =>
    intro e m; unfold replFlt; split
    · next h => subst h; exact (hab e m).symm
    · exact Iff.rfl
  | symbol σ =>
    intro e m; unfold replFlt; split
    · next h => subst h; exact (hab e m).symm
    · exact Iff.rfl
  | application p q ihp ihq =>
    intro e m; unfold replFlt; split
    · next h => subst h; exact (hab e m).symm
    · simp only [Pattern.interpret, ihp, ihq]
  | implication p q ihp ihq =>
    intro e m; unfold replFlt; split
    · next h => subst h; exact (hab e m).symm
    · simp only [Pattern.interpret, ihp, ihq]
  | existential x p ih =>
    intro e m; unfold replFlt; split
    · next h => subst h; exact (hab e m).symm
    · simp only [Pattern.interpret, ih]
  | mu X p ih =>
    intro e m; unfold replFlt; split
    · next h => subst h; exact (hab e m).symm
    · simp only [Pattern.interpret, ih]

/-- The sentence of a row with its Float literal written as Γ's axiom writes it. -/
noncomputable def sentFlt (row : Nat × Nat × String × String × String) (ad : AxiomDecl) : P :=
  replFlt (dvFloat row.2.2.2.1) (dvFloat row.2.2.2.2) (trS ad).pat

/-- The rows of the 26 rules whose two literals differ. -/
def litRowsApart : List (Nat × Nat × String × String × String) := litRows.filter (·.1 != 15)

theorem litRowsApart_indices : litRowsApart.map (·.2.1) = ((List.range 27).map (174 + ·)).erase 189 := by
  decide +kernel

/-- **Γ's axiom of each of the 26 rules is its sentence, with the literal written as Γ writes it,
with the conjunct `⌈r⌉` more on the left side** (kernel): for each row `(j, i, n, t, g)` of
`litRowsApart`, the sentence i with `\dv{SortFloat{}}(t)` replaced by `\dv{SortFloat{}}(g)` and
Γ's axiom of rule j are a pair of `TieRulePair.ruleTextB`. -/
theorem rules_flt_tie : litRowsApart.all (fun row =>
    match c.rules[row.1]?, sentAt row.2.1 with
    | some r, some ad => TieRulePair.ruleTextB (sentFlt row ad) (prioRuleK c r)
    | _, _ => false) = true := by
  decide +kernel

private theorem rule_from_text_of_denotes (H : HookParams) :
    ∀ row ∈ litRowsApart, ∀ ad, sentAt row.2.1 = some ad →
      ∀ it, (ruleItems (cH H))[row.1]? = some it →
        ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
          I ⊧ᴵP TiePair.Texts [(trS ad).pat] →
          (∀ e m, (dvFloat row.2.2.2.1).interpret I e m ↔ (dvFloat row.2.2.2.2).interpret I e m) →
          I ⊧ᴵ it.pat := by
  intro row hrow ad had it hit M _ I hI hF
  have hc := List.all_eq_true.mp rules_flt_tie row hrow
  rw [TiePair.ruleItems_withHooks] at hit
  unfold ruleItems at hit
  rw [List.getElem?_map] at hit
  cases hr : c.rules[row.1]? with
  | none => rw [hr] at hit; cases hit
  | some r =>
    rw [hr] at hit hc
    rw [had] at hc
    cases hit
    have ht : I ⊧ᴵ sentFlt row ad := fun e m =>
      (interp_replFlt hF _ e m).mpr (hI _ (Or.inl (List.mem_singleton_self _)) e m)
    exact TieRulePair.rule_weaker (TiePair.defOK_texts hI) hc ht

/-- W1 for the 26 rules under the original all-rows denotation hypothesis. -/
theorem rules_from_text_flt (H : HookParams) :
    ∀ row ∈ litRowsApart, ∀ ad, sentAt row.2.1 = some ad →
      ∀ it, (ruleItems (cH H))[row.1]? = some it →
        ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
          I ⊧ᴵP TiePair.Texts [(trS ad).pat] → FloatLitDenotes I → I ⊧ᴵ it.pat := by
  intro row hm ad ha it hi M _ I hT hF
  exact rule_from_text_of_denotes H row hm ad ha it hi hT (hF row (List.mem_filter.mp hm).1)

/-- The five changed spellings of infinity and their explicit-format partners. -/
def infinityRows := litRowsApart.filter fun row => (Spec.infinityValue? row.2.2.2.1).isSome

theorem infinity_indices : infinityRows.map (·.1) = [9, 10, 12, 13, 14] := by decide +kernel

private theorem infinity_pairs : infinityRows.all (fun row =>
    (Spec.infinityValue? row.2.2.2.1).any fun v =>
      Spec.infinityValue? row.2.2.2.2 == some v) = true := by decide +kernel

/-- For every hook interpretation, the hooked-sort sentences discharge the denotation premise
of the written-rule proof for each infinity whose spelling changes. -/
theorem rules_from_text_infinity (H : HookParams) :
    ∀ row ∈ infinityRows, ∀ ad, sentAt row.2.1 = some ad →
      ∀ it, (ruleItems (cH H))[row.1]? = some it →
        ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
          I ⊧ᴵP TiePair.Texts [(trS ad).pat] → I ⊧ᴵP Spec.specFull kore → I ⊧ᴵ it.pat := by
  intro row hm ad ha it hi M _ I hT hI
  have h := List.all_eq_true.mp infinity_pairs row hm
  simp only [Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨v, hl, hr⟩ := h
  exact rule_from_text_of_denotes H row (List.mem_filter.mp hm).1 ad ha it hi hT
    (InfinityLiteral.same_denotation hI (s := "SortFloat") (by decide +kernel)
      (ClosureEntail.memD_iff.mp (by decide +kernel)) hl hr)

-- Check the executable certificate on the rule items built by the reader.
#eval show IO Unit from do
  let .ok k := Kore.parseDefinition (← IO.FS.readFile "f2-examples/e6-float-literals.kompile.kore")
    | throw (IO.userError "unreadable Float fixture")
  let .ok d := Parse.parse k | throw (IO.userError "Float fixture refused by reader")
  let hits := (ruleItems d.sem).zipIdx.filterMap fun (it, i) =>
    if InfinityLiteral.ruleMatch k it then some i else none
  unless hits == [9, 10, 12, 13, 14] do
    throw (IO.userError s!"infinity spelling certificates at rule indices {hits}")
  let token : P := sym (.dv "+Infinity") ⬝ sym (.sort "SortString")
  unless InfinityLiteral.normalize k token == token do
    throw (IO.userError "infinity normalization changed a String literal")
  let S := Spec.namedSort "SortFloat"
  let emits (schema : Reverse.Schema) (args : Reverse.Arguments) := (schema.emit k args).isSome
  unless emits (.infinityOne S) (.spelling "Infinity") &&
      emits (.infinitySame S) (.spellings "+Infinity" "Infinityp53x11") &&
      emits (.infinityApart S) (.spellings "-Infinity" "InfinityD") &&
      emits (.infinityApart S) (.spellings "Infinity" "Infinityf") do
    throw (IO.userError "missing Float infinity schema instance")
  if emits (.infinitySame S) (.spellings "Infinity" "Infinityf") ||
      emits (.infinityApart S) (.spellings "Infinityf" "+InfinityP24X8") ||
      emits (.infinityOne S) (.spelling "NaN") || emits (.infinityOne S) (.spelling "1.0") then
    throw (IO.userError "unexpected Float infinity schema instance")

#guard Spec.infinityValue? "+InfinityP001X08" == some ⟨false, 1, 8⟩
#guard Spec.infinityValue? "-Infinityp24x1" == some ⟨true, 24, 1⟩
#guard ["1.0", "NaN", "NaNf", "+NaN", "infinity", "Infinityp0x8", "Infinityp24x0",
        "Infinitypx8", "Infinityp24", "Infinityp24x8f"].all (fun l => (Spec.infinityValue? l).isNone)

/-! ## What is shown of FloatLitDenotes, and why no model of Γ is -/

/-- **The reader reads both literals of each row as one datum** (kernel): `Parse.floatLit?` gives
the text's string a datum, the text of that datum is the string Γ writes (`Lit.text`), and it gives
that string the same datum. -/
theorem floatLit_rows : litRows.all (fun row =>
    (Parse.floatLit? row.2.2.2.1).isSome &&
    (Parse.floatLit? row.2.2.2.1).map Lit.text == some row.2.2.2.2 &&
    Parse.floatLit? row.2.2.2.2 == Parse.floatLit? row.2.2.2.1) = true := by
  decide +kernel

/-- Every symbol is every element, and every application is every element. -/
def allFltI : Interpretation KoreAML.Sym Unit := { evalSymb := fun _ _ => True, evalApp := fun _ _ _ => True }

/-- A pattern's truth at `allFltI`, where it has no set variable and no `μ`. -/
def trivFlt : P → Bool
  | .evar _ => true
  | .svar _ => false
  | .bottom => false
  | .symbol _ => true
  | .application p q => trivFlt p && trivFlt q
  | .implication p q => !trivFlt p || trivFlt q
  | .existential _ p => trivFlt p
  | .mu _ _ => false

/-- Whether a pattern has no set variable and no `μ`. -/
def noSvarFlt : P → Bool
  | .svar _ => false
  | .mu _ _ => false
  | .application p q => noSvarFlt p && noSvarFlt q
  | .implication p q => noSvarFlt p && noSvarFlt q
  | .existential _ p => noSvarFlt p
  | _ => true

theorem interp_allFltI : ∀ (p : P), noSvarFlt p = true → ∀ (e : Valuation Unit),
    (p.interpret allFltI e () ↔ trivFlt p = true) := by
  intro p
  induction p with
  | evar x => intro _ e; simp [Pattern.interpret, trivFlt]
  | svar X => intro h; simp [noSvarFlt] at h
  | bottom => intro _ e; simp [Pattern.interpret, trivFlt]
  | symbol σ => intro _ e; simp [Pattern.interpret, trivFlt, allFltI]
  | application p q ihp ihq =>
    intro h e
    simp only [noSvarFlt, Bool.and_eq_true] at h
    simp only [Pattern.interpret, trivFlt, Bool.and_eq_true, allFltI, and_true]
    exact ⟨fun ⟨(), (), hp, hq⟩ => ⟨(ihp h.1 e).mp hp, (ihq h.2 e).mp hq⟩,
      fun ⟨hp, hq⟩ => ⟨(), (), (ihp h.1 e).mpr hp, (ihq h.2 e).mpr hq⟩⟩
  | implication p q ihp ihq =>
    intro h e
    simp only [noSvarFlt, Bool.and_eq_true] at h
    simp only [Pattern.interpret, trivFlt, Bool.or_eq_true, Bool.not_eq_true']
    rw [ihp h.1 e, ihq h.2 e]
    cases trivFlt p <;> simp
  | existential x p ih =>
    intro h e
    simp only [noSvarFlt] at h
    simp only [Pattern.interpret, trivFlt]
    exact ⟨fun ⟨_, hp⟩ => (ih h _).mp hp, fun hp => ⟨(), (ih h _).mpr hp⟩⟩
  | mu X p => intro h; simp [noSvarFlt] at h

/-- The 26 sentences. -/
noncomputable def sentsApart : List AxiomDecl := litRowsApart.filterMap (sentAt ·.2.1)

theorem sentsApart_indices : sentsApart.map (·.index) = ((List.range 27).map (174 + ·)).erase 189 := by
  decide +kernel

/-- The 26 sentences hold at `allFltI` (kernel). -/
theorem sentsApart_triv : sentsApart.all (fun ad => noSvarFlt (trS ad).pat && trivFlt (trS ad).pat) = true := by
  decide +kernel

/-- **FloatLitDenotes is consistent with the 26 sentences**: `allFltI`, over one element, is a
model of the 26 sentences with definedness at which FloatLitDenotes holds. It is no model of Γ, and
nothing here shows a model of Γ at which FloatLitDenotes holds. -/
theorem floatLitDenotes_sat :
    (allFltI ⊧ᴵP TiePair.Texts (sentsApart.map fun ad => (trS ad).pat)) ∧ FloatLitDenotes allFltI := by
  refine ⟨?_, fun _ _ _ _ => Iff.rfl⟩
  intro φ hφ e m
  cases m
  rcases hφ with hφ | ⟨x, rfl⟩
  · obtain ⟨ad, had, rfl⟩ := List.mem_map.mp hφ
    have h := List.all_eq_true.mp sentsApart_triv ad had
    simp only [Bool.and_eq_true] at h
    exact (interp_allFltI _ h.1 e).mpr h.2
  · exact (interp_allFltI _ rfl e).mpr rfl


/-- **Γ reads each text string at sorts other than Float** (kernel): for each row of `litRowsApart`
`(j, i, n, t, g)`, the token t is a value of KConfigVar and of String, so is the token g of
KConfigVar, the two are distinct values, and KConfigVar and String are among `distinctSorts`. So
`ΓDomains` holds that `\dv{SortKConfigVar{}}(t)` is one element and that it is not
`\dv{SortKConfigVar{}}(g)`, and a reading of the symbol `\dv(t)` as that of `\dv(g)` is no model of Γ. -/
theorem dv_read_elsewhere : litRowsApart.all (fun (_, _, _, t, g) =>
      c.sortOf (.dv Srt.kconfigVar (.tok t)) == some Srt.kconfigVar &&
      c.sortOf (.dv Srt.string (.tok t)) == some Srt.string &&
      c.sortOf (.dv Srt.kconfigVar (.tok g)) == some Srt.kconfigVar &&
      GroundTerm.cmp (.dv Srt.kconfigVar (.tok t)) (.dv Srt.kconfigVar (.tok g)) != .eq) = true ∧
    (distinctSorts c).contains Srt.kconfigVar = true ∧ (distinctSorts c).contains Srt.string = true := by
  decide +kernel

/-! ## Sentence 151 of e3-eq-exists-ml-in-or-float, under `FloatLitDenotes`

The equation `f(X) = X #Or (#Exists B:Float. (B #And {B #Equals X +Float 1.0}))` writes the literal
`1.0` of row 0 of `litRows`; Γ's item 0 of that text writes the datum's text (`Lit.text`) in its
place, and is the existential clause the reader gives for the sentence (the binder renamed in its
alternative, as on the Int text: `TieExClauseShapes.InOrInt`). With `\dv{SortFloat{}}("1.0")` replaced
by Γ's string (`sent151`), the two shapes share their parts (`text_shape151`, `gamma_shape151`) and
hold in the same interpretations with the signature's facts (`iff151`). -/

namespace InOrFloat

open KoreAML.TieFR KCore.TieExClause

kore_term kore from "f2-examples/e3-eq-exists-ml-in-or-float.kompile.kore"
definition_of defn from "f2-examples/e3-eq-exists-ml-in-or-float.kompile.kore"
user_axioms U from "f2-examples/e3-eq-exists-ml-in-or-float.kompile.kore" module "E3-EQ-EXISTS-ML-IN-OR-FLOAT"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H
noncomputable def trS (ad : AxiomDecl) : Item := trAxiom kore.symbolDecls kore.aliasNames ad

set_option maxHeartbeats 1000000 in
theorem coreOK : c.coreOK = true := by decide_cheap
theorem coreOKH (H : HookParams) : (cH H).coreOK = true := (Semantics.coreOK_withHooks c H).trans coreOK

theorem nameFloat (H : HookParams) : (cH H).sortName (Srt.float) = "Float" :=
  (by decide +kernel : c.sortName (Srt.float) = "Float")
theorem ltFloat (H : HookParams) : (Srt.float : Srt) < nRegSorts + (cH H).sortNames.length :=
  (by decide +kernel : (Srt.float : Srt) < nRegSorts + c.sortNames.length)

/-- The row of `litRows` whose literal sentence 151 writes. -/
def row151 : Nat × Nat × String × String × String :=
  (0, 174, "1", "1.0", "10000000000000000000000000000000000000000000000000000e-52p53x11")
theorem row151_mem : row151 ∈ litRows := by decide

/-- Sentence 151 with its Float literal written as Γ's item writes it. -/
noncomputable def sent151 : P := replFlt (dvFloat row151.2.2.2.1) (dvFloat row151.2.2.2.2) (trS U.ax151).pat

noncomputable def tbl151 : VarTable := tableOf U.ax151.ax.sortVars U.ax151.ax.pattern
noncomputable abbrev ctx151 : Ctx := ⟨tbl151, kore.aliasNames⟩
noncomputable def ws151 : List P := guardsOf U.ax151.ax
noncomputable def r151 : EVar := tbl151.ev (sortVarKey Rv)
noncomputable def prem151 : P := tr ctx151 (premK U.ax151.ax.pattern)
noncomputable def S151 : P := trSort tbl151 (srt "Float")
noncomputable def F151 : P := tr ctx151 (lhsK U.ax151.ax.pattern)
noncomputable def ens151 : P := tr ctx151 (ensK U.ax151.ax.pattern)
/-- The right side the text writes. -/
noncomputable def K151 : Kore.Pattern := rhsK U.ax151.ax.pattern
noncomputable def y151 : EVar := exVK tbl151 (argK 1 K151)
noncomputable def y2151 : EVar := ⟨5⟩
noncomputable def X151 : P := tr ctx151 (argK 0 K151)
/-- The binder's body, its literal written as Γ writes it. -/
noncomputable def psi151 : P :=
  replFlt (dvFloat row151.2.2.2.1) (dvFloat row151.2.2.2.2) (tr ctx151 (argK 1 (exBK (argK 1 K151))))

theorem text_shape151 : sent151 = eqnPat ws151 r151 prem151 S151 F151 (sAnd (sOr S151 X151 (sExists y151 S151 (sAnd (.evar y151) psi151))) ens151) := by
  decide +kernel

theorem gamma_shape151 : (TiePair.gammaPats c)[0]? = some (eqnPat ws151 r151 prem151 S151 F151 (sAnd (sExists y151 S151 (sAnd (.evar y151) (sAnd (sTop S151) (sOr S151 (sIn S151 S151 (.evar y151) X151) (sExists y2151 S151 (sAnd (sIn S151 S151 (.evar y151) (.evar y2151)) (psi151.substEvar y151 (.evar y2151)))))))) ens151)) := by
  decide +kernel

theorem guard_r151 : sortGuard r151 ∈ ws151 := by decide +kernel
theorem X_free151 : X151.isFreeEvar y151 = false := by decide +kernel
theorem yy151 : y151 ≠ y2151 := by decide +kernel
theorem ren_ok151 : Faithful.renOK y151 y2151 psi151 = true := by decide +kernel
theorem y2_free151 : psi151.isFreeEvar y2151 = false := by decide +kernel

theorem iff151 (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (F : TieFRSig.SigFacts (cH H) I) :
    (I ⊧ᴵ eqnPat ws151 r151 prem151 S151 F151 (sAnd (sExists y151 S151 (sAnd (.evar y151) (sAnd (sTop S151) (sOr S151 (sIn S151 S151 (.evar y151) X151) (sExists y2151 S151 (sAnd (sIn S151 S151 (.evar y151) (.evar y2151)) (psi151.substEvar y151 (.evar y2151)))))))) ens151)) ↔ (I ⊧ᴵ sent151) := by
  rw [text_shape151]
  obtain ⟨σ, hS⟩ := sortAtN F (nameFloat H) (ltFloat H) tbl151
  exact eqnPat_of_body F.defOK F.ceilDef hS guard_r151 (guardsOf_pred F.defOK U.ax151.ax) fun e m hat a ha =>
    inOrEx_body F.defOK F.ceilDef hS X_free151 yy151
      (fun v w m => renamed_body ren_ok151 y2_free151 (Or.inr (Or.inl rfl)) e v w m) ha

theorem tie151 (H : HookParams) :
    (∀ it, (Faithful.fnItems (cH H))[0]? = some it → (TiePair.Texts [sent151] ∪ Faithful.ΓSig (cH H)) ⊧ it.pat) ∧
      (Faithful.Γ (cH H) ⊧ sent151) :=
  tie_of_iff (coreOKH H) (by rw [TiePair.gammaPats_withHooks]; exact gamma_shape151) fun F _ => iff151 H F

/-- At an interpretation meeting `FloatLitDenotes`, sentence 151 and `sent151` hold together. -/
theorem sent151_iff {M : Type} {I : Interpretation KoreAML.Sym M} (hF : FloatLitDenotes I) :
    (I ⊧ᴵ sent151) ↔ (I ⊧ᴵ (trS U.ax151).pat) :=
  ⟨fun h e m => (interp_replFlt (hF row151 row151_mem) _ e m).mp (h e m),
   fun h e m => (interp_replFlt (hF row151 row151_mem) _ e m).mpr (h e m)⟩

/-- **W1 for sentence 151, under FloatLitDenotes**: for every H, Γ's item 0 of the text holds in
every model of sentence 151 (with definedness) and `ΓSig (cH H)` at which FloatLitDenotes holds. -/
theorem ex_from_text151_flt (H : HookParams) :
    ∀ it, (Faithful.fnItems (cH H))[0]? = some it →
      ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
        I ⊧ᴵP (TiePair.Texts [(trS U.ax151).pat] ∪ Faithful.ΓSig (cH H)) → FloatLitDenotes I → I ⊧ᴵ it.pat := by
  intro it hit M _ I hI hF
  refine (tie151 H).1 it hit (M := M) (I := I) fun φ hφ => ?_
  rcases hφ with (hφ | ⟨x, rfl⟩) | hφ
  · rw [List.mem_singleton.mp hφ]
    exact (sent151_iff hF).mpr (hI _ (Or.inl (Or.inl (List.mem_singleton_self _))))
  · exact hI _ (Or.inl (Or.inr ⟨x, rfl⟩))
  · exact hI _ (Or.inr hφ)

/-- **E for sentence 151, under FloatLitDenotes**: for every H, sentence 151 holds in every model of
`Γ (cH H)` at which FloatLitDenotes holds. -/
theorem ex_entailed151_flt (H : HookParams) :
    ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
      I ⊧ᴵP Faithful.Γ (cH H) → FloatLitDenotes I → I ⊧ᴵ (trS U.ax151).pat :=
  fun hI hF => (sent151_iff hF).mp ((tie151 H).2 hI)

/-- The same over `Γc (cH H)`, the text's theory (it reads a confined sort). -/
theorem ex_entailed_c151_flt (H : HookParams) :
    ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
      I ⊧ᴵP Faithful.Γc (cH H) → FloatLitDenotes I → I ⊧ᴵ (trS U.ax151).pat :=
  fun hIc hF => ex_entailed151_flt H (fun φ hφ => hIc φ (Or.inl hφ)) hF

end InOrFloat

end KCore.TieE6FloatLiteralsRules

#check @KCore.TieE6FloatLiteralsRules.rules_len
#check @KCore.TieE6FloatLiteralsRules.rule_lits
#check @KCore.TieE6FloatLiteralsRules.lits_apart
#check @KCore.TieE6FloatLiteralsRules.rule189_tie
#check @KCore.TieE6FloatLiteralsRules.rule189_from_text
#print axioms KCore.TieE6FloatLiteralsRules.rule_lits
#print axioms KCore.TieE6FloatLiteralsRules.lits_apart
#print axioms KCore.TieE6FloatLiteralsRules.rule189_tie
#print axioms KCore.TieE6FloatLiteralsRules.rule189_from_text
#check @KCore.TieE6FloatLiteralsRules.FloatLitDenotes
#check @KCore.TieE6FloatLiteralsRules.litRowsApart_indices
#check @KCore.TieE6FloatLiteralsRules.rules_flt_tie
#check @KCore.TieE6FloatLiteralsRules.rules_from_text_flt
#check @KCore.TieE6FloatLiteralsRules.floatLit_rows
#check @KCore.TieE6FloatLiteralsRules.sentsApart_indices
#check @KCore.TieE6FloatLiteralsRules.floatLitDenotes_sat
#print axioms KCore.TieE6FloatLiteralsRules.rules_flt_tie
#print axioms KCore.TieE6FloatLiteralsRules.rules_from_text_flt
#print axioms KCore.TieE6FloatLiteralsRules.floatLit_rows
#print axioms KCore.TieE6FloatLiteralsRules.floatLitDenotes_sat
#check @KCore.TieE6FloatLiteralsRules.dv_read_elsewhere
#print axioms KCore.TieE6FloatLiteralsRules.dv_read_elsewhere
#check @KCore.TieE6FloatLiteralsRules.InOrFloat.text_shape151
#check @KCore.TieE6FloatLiteralsRules.InOrFloat.gamma_shape151
#check @KCore.TieE6FloatLiteralsRules.InOrFloat.ex_from_text151_flt
#check @KCore.TieE6FloatLiteralsRules.InOrFloat.ex_entailed151_flt
#check @KCore.TieE6FloatLiteralsRules.InOrFloat.ex_entailed_c151_flt
#print axioms KCore.TieE6FloatLiteralsRules.InOrFloat.ex_from_text151_flt
#print axioms KCore.TieE6FloatLiteralsRules.InOrFloat.ex_entailed151_flt
#print axioms KCore.TieE6FloatLiteralsRules.InOrFloat.ex_entailed_c151_flt
