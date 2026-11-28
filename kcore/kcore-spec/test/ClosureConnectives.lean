import KcoreSpec.ClosureMatch
import KcoreSpec.Kore.Build

namespace ClosureConnectiveTest
open KCore ClosureEntail KoreAML ML

/-- Two binary symbols with an explicitly written functional sentence at Bool. -/
private def text (rightLaw : Bool) : Kore.Definition :=
  let boolDecl := Kore.Sentence.hookedSort ⟨⟨⟨"SortBool"⟩⟩, [], [attrStr "hook" "BOOL.Bool"]⟩
  let decls := ["left", "right"].map fun f => symbolDecl f ["Bool", "Bool"] "Bool" []
  let laws := (if rightLaw then ["left", "right"] else ["left"]).map fun f =>
    functionalAx f ["Bool", "Bool"] "Bool"
  ⟨[], [⟨⟨⟨"M"⟩⟩, boolDecl :: decls ++ laws, []⟩]⟩

/-- The written intersection with an element variable picks one alternative of the union.
The source and both destinations share the configuration and successor. -/
private def splitRequirement (rightArm rightLaw : Bool) : Bool := Id.run do
  let s := "SortBool"
  let B := RuleRequirement.named s
  let x : EVar := ⟨1⟩
  let y : EVar := ⟨2⟩
  let z : EVar := ⟨3⟩
  let next : EVar := ⟨4⟩
  let app := fun f => sym (.symbol f) ⬝ .evar x ⬝ .evar y
  let cfg := app "configuration"
  let rhs := sym (.symbol "successor")
  let branch := fun bs g => bindAll bs (((cfg ⋀ RuleRequirement.test s s g true) ⋀
    sCeil B B rhs) ⋀ (next ∈∈ rhs))
  let bs := [(x,B), (y,B)]
  let p := branch (bs ++ [(z,B)]) (sAnd (sOr B (app "left") (app "right")) (.evar z))
  let ds := (if rightArm then ["left", "right"] else ["left"]).map fun f => branch bs (app f)
  return disjunctsCover (text rightLaw) [] p ds

#guard splitRequirement true true
#guard !splitRequirement false true
#guard !splitRequirement true false

/-- Run the real reader, gates and closure matcher on the supplied kompiled files. -/
def certify (path : String) : IO Unit := do
  let .ok k := Kore.parseDefinition (← IO.FS.readFile path) | throw (IO.userError s!"parse failed at {path}")
  let .ok d := Parse.parse k | throw (IO.userError s!"reader refused {path}")
  unless gates [.appliedRuleBlocks] k d.sem && topMatch k d.sem do
    throw (IO.userError s!"closure refused {path}")
  IO.println s!"closure matched {path}"

#eval show IO Unit from do
  for fixture in ["e3-ml-rule-lhs-exists", "e3-ml-rule-lhs-top", "e3-ml-rule-lhs-not",
      "mapkeyfn", "mllhsandp", "e3-ml-req-and", "e3-ml-req-or", "mlreqnot", "mlreqandapp"] do
    certify s!"f2-examples/{fixture}.kompile.kore"
end ClosureConnectiveTest

def main (paths : List String) : IO Unit := paths.forM ClosureConnectiveTest.certify
