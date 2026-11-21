/-
  T-alias under T-assoc (KcoreSpec/Kore/Translate.lean, `tr`): an application of an alias is the
  untranslated marker `‹UNTRANSLATED alias …›` whether it is written plainly, under `\left-assoc` or
  under `\right-assoc`, at any number of operands; a symbol head under either wrapper is the nested
  application T-assoc gives.
  - Two and three operands of the binary alias `keep`: the plain, left-assoc and right-assoc
    spellings all translate to the marker, at any variable table.
  - The control: a symbol head `f` (not an alias) under each wrapper, at two and three operands,
    nests as `f(f(φ₁,φ₂),φ₃)` and `f(φ₁,f(φ₂,φ₃))`, and at two operands both are `f(φ₁,φ₂)`.
  - A wrapped alias under a sorted connective: in a parsed definition declaring
    `alias keep{}(S{},S{}) : S{} where keep{}(X,Y) := X`, the translated axioms
    `\equals{S{},S{}}(\left-assoc{}(keep{}(X,Y)), X)` and the right-assoc three-operand one hold the
    marker, and the axiom equating the plain and the wrapped call has the marker on both sides;
    the same axioms with the declared symbol `f` hold none.
-/
import KcoreSpec.Kore.Translate
import KcoreSpec.Kore.Build

set_option autoImplicit false

namespace TrAssocAliasTest

open ML KoreAML

private def sS : Kore.KSort := .ctor ⟨⟨"S"⟩⟩ []
private def x := KoreAML.ev "X" sS
private def y := KoreAML.ev "Y" sS
private def z := KoreAML.ev "Z" sS
private def keep : Kore.SymbolIdent := ⟨⟨"keep"⟩⟩
private def f : Kore.SymbolIdent := ⟨⟨"f"⟩⟩
private def marker : P := sym (.untranslated "alias keep")

/-! ## An alias head: the marker in every spelling -/

example (t : VarTable) :
    let c : Ctx := ⟨t, ["keep"]⟩
    tr c (.app keep [] [x, y]) = marker ∧
    tr c (.leftAssoc keep [] [x, y]) = marker ∧
    tr c (.rightAssoc keep [] [x, y]) = marker :=
  ⟨rfl, rfl, rfl⟩

example (t : VarTable) :
    let c : Ctx := ⟨t, ["keep"]⟩
    tr c (.app keep [] [x, y, z]) = marker ∧
    tr c (.leftAssoc keep [] [x, y, z]) = marker ∧
    tr c (.rightAssoc keep [] [x, y, z]) = marker :=
  ⟨rfl, rfl, rfl⟩

/-! ## A symbol head: the nested applications -/

example (t : VarTable) :
    let c : Ctx := ⟨t, ["keep"]⟩
    tr c (.app f [] [x, y]) = sym (.symbol "f") ⬝ tr c x ⬝ tr c y ∧
    tr c (.leftAssoc f [] [x, y]) = sym (.symbol "f") ⬝ tr c x ⬝ tr c y ∧
    tr c (.rightAssoc f [] [x, y]) = sym (.symbol "f") ⬝ tr c x ⬝ tr c y :=
  ⟨rfl, rfl, rfl⟩

example (t : VarTable) :
    let c : Ctx := ⟨t, ["keep"]⟩
    let hd : P := sym (.symbol "f")
    tr c (.app f [] [x, y, z]) = hd ⬝ tr c x ⬝ tr c y ⬝ tr c z ∧
    tr c (.leftAssoc f [] [x, y, z]) = hd ⬝ (hd ⬝ tr c x ⬝ tr c y) ⬝ tr c z ∧
    tr c (.rightAssoc f [] [x, y, z]) = hd ⬝ tr c x ⬝ (hd ⬝ tr c y ⬝ tr c z) :=
  ⟨rfl, rfl, rfl⟩

/-! ## A wrapped alias under a sorted connective, in a parsed definition -/

/-- Whether a pattern holds an untranslated marker. -/
private def hasMarker : P → Bool
  | .symbol (.untranslated _) => true
  | .mu _ p | .existential _ p => hasMarker p
  | .application p q | .implication p q => hasMarker p || hasMarker q
  | _ => false

example (t : VarTable) :
    hasMarker (tr ⟨t, ["keep"]⟩ (.equals sS sS (.leftAssoc keep [] [x, y]) x)) = true ∧
    hasMarker (tr ⟨t, ["keep"]⟩ (.equals sS sS (.rightAssoc keep [] [x, y, z]) x)) = true ∧
    hasMarker (tr ⟨t, ["keep"]⟩ (.equals sS sS (.leftAssoc f [] [x, y]) x)) = false :=
  ⟨rfl, rfl, rfl⟩

private def source := String.intercalate "\n" [
  "[]", "module REVIEW", " sort S{} []",
  " symbol f{}(S{},S{}) : S{} []",
  " alias keep{}(S{},S{}) : S{} where keep{}(X:S{},Y:S{}) := X:S{} []",
  " axiom{} \\equals{S{},S{}}(keep{}(X:S{},Y:S{}),\\left-assoc{}(keep{}(X:S{},Y:S{}))) []",
  " axiom{} \\equals{S{},S{}}(\\left-assoc{}(keep{}(X:S{},Y:S{})),X:S{}) []",
  " axiom{} \\equals{S{},S{}}(\\right-assoc{}(keep{}(X:S{},Y:S{},Z:S{})),X:S{}) []",
  " axiom{} \\equals{S{},S{}}(\\left-assoc{}(f{}(X:S{},Y:S{})),X:S{}) []",
  " axiom{} \\equals{S{},S{}}(\\right-assoc{}(f{}(X:S{},Y:S{},Z:S{})),X:S{}) []",
  "endmodule []"]

/-- The parsed definition: the alias `keep`; the first axiom's two sides are each the marker;
the wrapped alias calls' axioms hold the marker; the wrapped symbol calls' hold none. -/
private def parsedWitness : Bool := Id.run do
  let .ok d := Kore.parseDefinition source | return false
  let [a1, a2, a3, a4, a5] := d.axiomDecls | return false
  let .equals _ _ lhs rhs := a1.ax.pattern | return false
  let c : Ctx := ⟨tableOf a1.ax.sortVars a1.ax.pattern, d.aliasNames⟩
  let tA := fun (ad : AxiomDecl) => (trAxiom d.symbolDecls d.aliasNames ad).pat
  return d.aliasNames == ["keep"] &&
    tr c lhs == marker && tr c rhs == marker &&
    hasMarker (tA a1) && hasMarker (tA a2) && hasMarker (tA a3) &&
    !hasMarker (tA a4) && !hasMarker (tA a5)

#guard parsedWitness

end TrAssocAliasTest
