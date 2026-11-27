/-
  The C2 evidence of the inert simplification on fixture e1-require-k-builtin-path: a user's file at
  a path ending `include/kframework/builtin/lemmas.k` (the directory of a K installation's builtin
  files) holding `rule (X +Int 2) -Int 2 => X [simplification]` in a module importing INT.
  The text is `f2-examples/e1-require-k-builtin-path.kompile.kore`: the kompiled text that
  `test/constructs/fixtures/e1-require-k-builtin-path/kompile.txt` records, with its paths restored.
  Run from the package root: `lake env lean -j1 test/InertE1RequireKBuiltinPath.lean`. Every
  statement is on the literal `defn`, for every interpretation H; nothing reads `Parse.parse` or
  `emit`.

  kompile writes the rule as `\implies{R}(\top{R}(), \equals{SortInt{}, R}(_-Int_(_+Int_(VarX, 2), 2),
  \and{SortInt{}}(VarX, \top{SortInt{}}())))` (axiom 161, `lemAx`), with a `Source` under
  `include/kframework/builtin/`. A place says where a sentence was written and nothing of what it
  states (an attribute is no axiom of Γ_D), so the sentence is read by what it states:
  - `lem_place`: its `Source` is a K installation's builtin file (`Parse.isKBuiltin`), and the
    sentence is no sentence of the library's text up to its place, by content
    (`Parse.isLibrarySentence`, `Parse.isLibraryText`): it is the user's lemma, not the library's;
  - `lem_class`: the reader leaves it out of Γ, inert, class `simplification`, as the same rule in
    any user's file;
  - `lem_text`: the sentence is `plusTwoMinusTwo`'s pattern, over the one sort variable `R`, and
    translated without the text's declarations;
  - `lem_ev`: **the sentence holds at values, for every H** (`EntailsAtValues`): at an integer x,
    `_+Int_` at x and 2 is x + 2 and `_-Int_` at x + 2 and 2 is x (`LibEv.Eqn.entailed_reg`).

  The direction is at values, not at every valuation: both heads are the registry's (INT.add,
  INT.sub), whose graphs Γ states at values (`ΓDomains`), and Int is no confined sort of this
  definition (`readsConfined_c`), so a model of Γ may hold an element of Int that no literal
  denotes, at which no item of Γ fixes `_+Int_` or `_-Int_`. The sentence over every element of
  Int is then no consequence of Γ; over the values it is integer arithmetic. It is the class
  `user lemma at values` of the tie's classes, the direction of `test/C3HookEqLib.lean`'s user
  equation of `_+Int_` and of the library's `I -Int 0 = I` (`TieE2SimpLabel.lib166_at_values`).
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.InertE1RequireKBuiltinPath

open KCore ML Faithful KoreAML LibEv

kore_term kore from "f2-examples/e1-require-k-builtin-path.kompile.kore"
definition_of defn from "f2-examples/e1-require-k-builtin-path.kompile.kore"
user_axioms U from "f2-examples/e1-require-k-builtin-path.kompile.kore" module "E1-REQUIRE-K-BUILTIN-PATH"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

/-- `tr s`: the item `Theory.ofDefinition kore` holds for the sentence. -/
noncomputable def trS (ad : AxiomDecl) : Item := trAxiom kore.symbolDecls kore.aliasNames ad

theorem coreOK : c.coreOK = true := by decide_cheap
theorem coreOKH (H : HookParams) : (cH H).coreOK = true := (Semantics.coreOK_withHooks c H).trans coreOK
theorem shapesOK_c : c.shapesOK = true := by decide_cheap
theorem shapesOKH (H : HookParams) : (cH H).shapesOK = true := shapesOK_c

/-- The definition reads no confined sort: its theory is Γ, and Int is not confined to its values. -/
theorem readsConfined_c : c.readsConfined = false := by decide +kernel

/-- The user's lemma, axiom 161 of the text. -/
noncomputable abbrev lemAx : AxiomDecl := U.ax161

/-- `(X +Int 2) -Int 2 => X`: `_-Int_` at `_+Int_` at `VarX` and 2, and 2, has the value of `VarX`. -/
def plusTwoMinusTwo : Eqn :=
  ⟨[("VarX", Srt.int)], Srt.int, none, .app intSub [.app intAdd [.var 0, intT 2], intT 2], .var 0⟩

theorem plusTwoMinusTwo_holds {c : Semantics} (hs : c.shapesOK = true) : plusTwoMinusTwo.Holds c := by
  intro σ hσ _
  obtain ⟨x, hx⟩ := int_at hs hσ 0 (n := "VarX") rfl
  simp only [plusTwoMinusTwo, intT, val, valList, allSome, hx, Option.bind_some, Option.map_some, dv_int,
    hv_intAdd, hv_intSub, Int.add_sub_cancel]

/-- **The sentence's place is a K installation's builtin file, and the sentence is no sentence of
the library's text**, by content, placed or not: it is read as the user's. -/
theorem lem_place : Parse.isKBuiltin lemAx.ax.attributes = true ∧
    Parse.isLibrarySentence (.axiom lemAx.ax) = false ∧ Parse.isLibraryText (.axiom lemAx.ax) = false := by
  decide +kernel

/-- The reader's class of the sentence: inert, a lemma, left out of Γ. -/
theorem lem_class : Parse.classifyShape (.axiom lemAx.ax) = .inert .simplification := by decide +kernel

/-- **The sentence is `plusTwoMinusTwo`'s pattern**, over the one sort variable `R`, and translated
without the text's declarations. -/
theorem lem_text : lemAx.ax.pattern = plusTwoMinusTwo.patR c.registryNames ∧ lemAx.ax.sortVars = [Rv] ∧
    plusTwoMinusTwo.regular c.registryNames = true ∧ plusTwoMinusTwo.typed c = true ∧
    (trS lemAx).pat = (trAxiom [] [] lemAx).pat := by
  decide +kernel

kernel_rfl typed_wh : ∀ H : HookParams, plusTwoMinusTwo.typed (cH H) = plusTwoMinusTwo.typed c

/-- **`(X +Int 2) -Int 2 = X` holds at values, for every H**: in every model of Γ, at every
valuation that sends `VarX` to a value. -/
theorem lem_ev (H : HookParams) : EntailsAtValues (cH H) lemAx (trS lemAx).pat := by
  rw [lem_text.2.2.2.2]
  exact Eqn.entailed_reg (coreOKH H) plusTwoMinusTwo lem_text.2.2.1 ((typed_wh H).trans lem_text.2.2.2.1)
    (plusTwoMinusTwo_holds (shapesOKH H)) lemAx lem_text.1 lem_text.2.1

end KCore.InertE1RequireKBuiltinPath

#print axioms KCore.InertE1RequireKBuiltinPath.lem_place
#print axioms KCore.InertE1RequireKBuiltinPath.lem_class
#print axioms KCore.InertE1RequireKBuiltinPath.lem_text
#print axioms KCore.InertE1RequireKBuiltinPath.lem_ev
