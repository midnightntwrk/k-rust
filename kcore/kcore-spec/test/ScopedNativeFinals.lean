import KcoreSpec.ScopedNativeFinals
import KcoreSpec.Kore.Import

namespace ScopedNativeFinalsTest
open KCore KCore.Parse KoreAML ML
open DeclarationRead.Native

kore_definition c29 from "../../krs/semantics/kore/native/controls/c29-h0-int-add/c29-h0-int-add.kore"
kore_definition c80 from "../../krs/semantics/kore/native/controls/c80-h1-unhooked-sortint/c80-h1-unhooked-sortint.kore"
kore_definition t413 from "../../krs/semantics/kore/texts/t413-inj-no-subsort-pair/t413-inj-no-subsort-pair.kore"

open Lean Elab Term in
elab "start_from% " path:str : term => do
  let input ← IO.FS.readFile path.getString
  let .ok p := Kore.parsePattern input | throwError "could not read the native start at {path}"
  return toExpr p

private def go := start_from% "../../krs/semantics/kore/native/controls/c29-h0-int-add/start.kore"
private def token := start_from% "../../krs/semantics/kore/native/controls/c80-h1-unhooked-sortint/start.kore"
private def a := start_from% "../../krs/semantics/kore/texts/t413-inj-no-subsort-pair/start.kore"
private def rs := [Spec.ReadingId.functionalAttr]

private def run (k : Kore.Definition) (p : Kore.Pattern) : Option (Sum Problem (String × Trace)) :=
  match readDefinition k with
  | .ok (.declarations d) => match execute d rs p with
    | .ok f => some (.inr (f.sort, f.trace))
    | .error why => some (.inl why)
  | _ => none

-- The start takes a step. Its only final is the normalized right side, distinct by
-- the written apartness sentence. In particular the executor cannot certify go as final.
example : run c29 go = some (.inr ("SortS", .step (ap "Lblc" [.dv (srt "N") "42"]))) := by decide +kernel
example : run c80 token = some (.inr ("SortInt", .stationary false)) := by decide +kernel
example : run t413 a = some (.inr ("SortA", .stationary false)) := by decide +kernel

-- Of the singleton certificates, the bare domain-value spelling is accepted exactly
-- when its text writes the one-value sentence. The sort has no integer hook in either case.
private def tokenOne : Kore.Definition := { c80 with modules := c80.modules.map fun m =>
  { m with sentences := m.sentences ++ [.axiom (Spec.dvOneAx (srt "Int") "+007")] } }
example : run tokenOne token = some (.inr ("SortInt", .stationary true)) := by decide +kernel

-- A differently named Bool carrier and a written functional axiom. The constant has
-- no functional declaration attribute. Its one-value proof uses the written sentence.
#eval show IO Unit from do
  let exampleText := fun (attrs ax : String) => "[] module M\n hooked-sort SortB{} " ++ attrs ++
    "\n symbol f{}() : SortB{} []\n axiom{R} " ++ ax ++ " [functional{}()]\n endmodule []"
  let law := "\\exists{R}(Y:SortB{},\\equals{SortB{},R}(Y:SortB{},f{}()))"
  let hook := "[hook{}(\"BOOL.Bool\")]"
  let read := fun attrs body => IO.ofExcept (Kore.parseDefinition (exampleText attrs body))
  let k ← read hook law
  unless run k (ap "f" []) == some (.inr ("SortB", .stationary true)) do
    throw (IO.userError "written functional axiom did not certify the local constant")
  for (attrs, body) in [("[hook{}(\"BOOL.Bool\"),hook{}(\"INT.Int\")]", law),
      ("[hook{}(\"UNKNOWN.Sort\")]", law), (hook, "\\top{SortB{}}()")] do
    let bad ← read attrs body
    if (readDefinition bad).isOk then throw (IO.userError "accepted malformed hook or functional axiom")

-- Replace the target by the source. The one-value sentence makes this a genuine
-- self-step; disjointness at the rule target cannot be certified.
private def loop : Kore.Definition := { c29 with modules := c29.modules.map fun m =>
  { m with sentences := m.sentences.map fun
      | .axiom ax => match ax.pattern with
        | .rewrites s l _ => .axiom { ax with pattern := .rewrites s l l }
        | _ => .axiom ax
      | s => s } }
example : run loop go = some (.inl (.unsupportedRule .apart)) := by decide +kernel

-- A stationary certificate entails absence of steps from each denoted start element.
example {k : Kore.Definition} {d : DeclarationRead (selectedText k 0)} {p : Kore.Pattern}
    (f : Final d rs p) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP TieCheck.theory rs [] [] (selectedText k 0)) (e : Valuation M) {x y : M}
    (hx : (KoreAML.den p).interpret I e x) (hs : SortedStep.Steps I x y) (b : Bool) :
    f.trace ≠ .stationary b := by
  intro eq
  have h := f.models hI
  rw [eq] at h
  exact (h.1 e x hx).2 y hs

end ScopedNativeFinalsTest
