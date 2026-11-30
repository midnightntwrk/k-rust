/-
  KVAR's hooked function String2KVar (substitution.md, hook STRING.string2token) on the construct
  fixture e6-param-kvar (`f2-examples/e6-param-kvar.kompile.kore`, the text its fixture's kompile.txt
  hashes, BUILTIN/ restored as K's builtin directory and FIXTURE/ as the fixture's directory relative
  to the tree). The reader reads it as a parameter symbol no hook implements (`impl = none`,
  `raw = false`; the fixture's params.txt), from String to the definition's own token sort KVar:
  Γ holds the interpretation's graph (`paramVal`). Admitted interpretations agree with
  domain values at KVar identifiers (`Definition.ParamsAdmitted`).

  The text declares String2KVar `total` (its `functional` axiom), and the `[total]` function
  freshKVar applies it: `freshKVar(I) => String2KVar("_" +String Int2String(I))`. So the statements
  of this text are about the interpretations total on String2KVar (`ParamsTotal c totalParams`,
  `totalParams = [String2KVar]`): under one that gives it no value somewhere, such as
  `HookParams.none`, freshKVar's totality is owed and the deciders do not confirm it
  (`total_needs_param`). Under a total one the deciders name no fact (`fnHyp`).

  The `param_undetermined` shape with two values (`param_undetermined_two`,
  KcoreSpec/ParamSchema.lean; DONE-0 C2, row `parameter`; C7 form (c)): over the interpretations
  admitted by the literal graph and totality, Γ entails neither that `String2KVar("1x")` is the KVar `x` nor that it is the
  KVar `y`. Extending the literal graph with `constH x` or `constH y` gives `x` or `y` there. These values
  are distinct elements, and both theories have models
  (`sound_hyp`). A KVar identifier cannot start with a digit (kk:t742), so kk:t529's
  unnamed-element reading leaves the choice at this string to the interpretation.

  Run from the package root: `lake env lean -j1 test/ParamE6KVar.lean`.
-/
import KcoreSpec.ParamSchema
import KcoreSpec.CoreDecide
import KcoreSpec.ParseCmd

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.ParamE6KVar

open KCore ML Faithful ParamSchema

definition_of defn from "f2-examples/e6-param-kvar.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem

/-- The name of String2KVar. -/
def s2kName : String := "LblString2KVar'LParUndsRParUnds'KVAR-COMMON'Unds'KVar'Unds'String"

/-- A String outside the KVar identifier syntax. -/
def str1x : GroundTerm := .dv Srt.string (.tok "1x")

private noncomputable abbrev kvarSort := (paramNamed c s2kName).sig.result

/-- The domain of the fixture's hooked sort (kk:t742), including the string built by freshKVar(-1). -/
theorem kvar_literals :
    ["a", "_", "_5", "Z_9"].all (fun t => c.sortOf (.dv kvarSort (.tok t)) == some kvarSort) ∧
    ["1x", "_-1", "x-y", "", "é"].all (fun t => (c.sortOf (.dv kvarSort (.tok t))).isNone) := by
  decide +kernel

/-- The term reader refuses an off-syntax KVar at the same point as an off-syntax Int. -/
example : (let N : Parse.Names := { sorts := c.sortNames, syms := [], kvarSorts := c.lib.kvarSorts };
    match Parse.term N [] (.dv (KoreAML.srt "KVar") "1x") with
    | .error e => e.reason == .literal
    | .ok _ => false) = true := by decide +kernel

/-- The KVar `x`: a token of String2KVar's result sort. -/
noncomputable def kvarX : GroundTerm := .dv (paramNamed c s2kName).sig.result (.tok "x")
/-- The KVar `y`. -/
noncomputable def kvarY : GroundTerm := .dv (paramNamed c s2kName).sig.result (.tok "y")

theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

theorem coreOK : c.coreOK = true := by decide_cheap

/-- The parameters the text declares total: String2KVar alone. -/
theorem totalParams_eq : defn.totalParams = [(paramNamed c s2kName).sig.name] := by decide +kernel

/-- The rank the text's function (`freshKVar`) is decided at. -/
def callOrder : List Nat := [386]

/-- With String2KVar not taken total, freshKVar's totality is named: `FnHyp` is not decided under
an interpretation that is not total on it. -/
theorem total_needs_param : c.totalObligationsRP callOrder [] = [386] := by decide +kernel

/-- Under every interpretation total on String2KVar the deciders name no fact: `FnHyp`. -/
theorem fnHyp (H : HookParams) (hH : ParamsTotal c defn.totalParams H) : FnHyp (c.withHooks H) :=
  fnHyp_decided_total c coreOK noRaw (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (ord := callOrder) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hH

private noncomputable abbrev s2k := paramNamed c s2kName

/-- At an identifier every admitted interpretation gives the KVar of that text. -/
theorem string2KVar_a (H : HookParams) (h : defn.ParamsAdmitted H) :
    Γ (c.withHooks H) ⊧ (paramApp (c.withHooks H) s2k.sig.name [.dv Srt.string (.tok "a")] ≡
      den (c.withHooks H) (.dv kvarSort (.tok "a"))) :=
  stringToken_literal h (k := s2k) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- At "1x" the admitted interpretations can give different KVars in models of Γ. -/
theorem string2KVar_undetermined :
    ¬ (∀ H : HookParams, defn.ParamsAdmitted H → Γ (c.withHooks H) ⊧
      (paramApp (c.withHooks H) (paramNamed c s2kName).sig.name [str1x] ≡ den (c.withHooks H) kvarX)) ∧
    ¬ (∀ H : HookParams, defn.ParamsAdmitted H → Γ (c.withHooks H) ⊧
      (paramApp (c.withHooks H) (paramNamed c s2kName).sig.name [str1x] ≡ den (c.withHooks H) kvarY)) := by
  have lookup : ∀ k ∈ c.params, c.lookupParam k.sig.name = some k := by decide +kernel
  have hx := defn.withTokenLiterals_admitted (H := constH kvarX) lookup
    (paramsTotal_constH (by decide +kernel : constTotal c defn.totalParams kvarX = true))
  have hy := defn.withTokenLiterals_admitted (H := constH kvarY) lookup
    (paramsTotal_constH (by decide +kernel : constTotal c defn.totalParams kvarY = true))
  exact param_undetermined_two c coreOK noRaw (k := s2k) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    defn.ParamsAdmitted hx hy (by decide +kernel) (by decide +kernel)
    (fnHyp _ hx.1) (fnHyp _ hy.1)

/- Extend the fixture with conversions to its imported Int and to a hookless token sort. -/
open Lean Elab Command in
run_cmd do
  let k ← IO.ofExcept (← Kore.parseFile "f2-examples/e6-param-kvar.kompile.kore")
  let extra ← IO.ofExcept (Kore.parseDefinition "[] module INT-CONVERSION
    sort SortTag{} [hasDomainValues{}(), token{}()]
    hooked-symbol LblStringToTag{}(SortString{}) : SortTag{} [function{}(), hook{}(\"STRING.string2token\"), total{}()]
    hooked-symbol LblStringToInt{}(SortString{}) : SortInt{} [function{}(), hook{}(\"STRING.string2token\"), total{}()]
    endmodule []")
  let some m := k.modules.getLast? | throwError "missing fixture module"
  let text := { k with modules := k.modules.dropLast ++
    [{ m with sentences := m.sentences ++ extra.modules.flatMap (·.sentences) }] }
  let d ← match Parse.parse text with
    | .ok d => pure d
    | .error r => throwError "Int conversion fixture refused: {r.toText}"
  liftCoreM <| addDecl <| .defnDecl {
    name := (← getCurrNamespace) ++ `intDef, levelParams := [], type := mkConst ``Definition,
    value := definitionExpr d, hints := .regular 0, safety := .safe }

private noncomputable abbrev s2i := paramNamed intDef.sem "LblStringToInt"

theorem stringToInt_07 (H : HookParams) (h : intDef.ParamsAdmitted H) :
    Γ (intDef.sem.withHooks H) ⊧ (paramApp (intDef.sem.withHooks H) s2i.sig.name [.dv Srt.string (.tok "07")] ≡
      den (intDef.sem.withHooks H) (int 7)) :=
  stringToken_literal h (k := s2i) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

example : intDef.stringTokenLiteral? s2i.sig.name [.dv Srt.string (.tok "abc")] = none := by decide +kernel

private noncomputable abbrev s2tag := paramNamed intDef.sem "LblStringToTag"

/-- A hookless token sort admits the token even when its text is no identifier. -/
example (H : HookParams) (h : intDef.ParamsAdmitted H) :
    Γ (intDef.sem.withHooks H) ⊧ (paramApp (intDef.sem.withHooks H) s2tag.sig.name [.dv Srt.string (.tok "1-x")] ≡
      den (intDef.sem.withHooks H) (.dv s2tag.sig.result (.tok "1-x"))) :=
  stringToken_literal h (k := s2tag) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end KCore.ParamE6KVar

/-- info: 'KCore.ParamE6KVar.string2KVar_undetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.ParamE6KVar.string2KVar_undetermined
