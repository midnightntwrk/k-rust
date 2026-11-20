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
  - The other 26 rules (`litRowsApart`) are tied under a hypothesis on the interpretation, not by
    the text alone: Γ's item applies the symbol of the datum's text, the sentence that of the text's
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
  - The hypothesis is not vacuous. `floatLit_rows` (kernel): `Parse.floatLit?` reads the text's
    string of each of the 27 rows as a datum whose text (`Lit.text`) is Γ's string, and reads Γ's
    string as the same datum: the two are one value by the reader's own reading of a literal.
    `floatLitDenotes_sat`: `allFltI` (one element, every symbol and every application all of it) is
    a model of the 26 sentences with definedness at which `FloatLitDenotes` holds. Not shown: a model
    of Γ at which it holds. The interpretation the model files build reads `\dv{s}(lit)` as the data
    of s whose `Lit.text` is lit, so there `\dv{SortFloat{}}(t)` is empty for the 26 strings t, none
    of which is a datum's text, and `FloatLitDenotes` fails there (argued, not kernel-checked).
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

/-- **W1 for the 26 rules, under FloatLitDenotes**: for every H, Γ's item of rule j (row
`(j, i, n, t, g)` of `litRowsApart`) holds in every model of sentence i (with definedness) in which
the two literals of the row denote one element. -/
theorem rules_from_text_flt (H : HookParams) :
    ∀ row ∈ litRowsApart, ∀ ad, sentAt row.2.1 = some ad →
      ∀ it, (ruleItems (cH H))[row.1]? = some it →
        ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
          I ⊧ᴵP TiePair.Texts [(trS ad).pat] → FloatLitDenotes I → I ⊧ᴵ it.pat := by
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
    have hrowL : row ∈ litRows := (List.mem_filter.mp hrow).1
    have ht : I ⊧ᴵ sentFlt row ad := fun e m =>
      (interp_replFlt (hF row hrowL) _ e m).mpr (hI _ (Or.inl (List.mem_singleton_self _)) e m)
    exact TieRulePair.rule_weaker (TiePair.defOK_texts hI) hc ht

/-! ## FloatLitDenotes is not vacuous -/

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

/-- **FloatLitDenotes is satisfiable with the 26 sentences**: `allFltI`, over one element, is a
model of the 26 sentences with definedness at which FloatLitDenotes holds. -/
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
