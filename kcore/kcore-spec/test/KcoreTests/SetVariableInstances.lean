import KcoreSpec.ParseCmd
import KcoreSpec.ReadRuleConn

/-! The positive-instance translation of the set-variable fixture chooses a
permitted step closure. Its upper bound on successors applies to this choice. -/

open Lean Elab Command KCore

namespace KcoreTests.SetVariableInstances

elab "positive_instance_definition " id:ident " from " path:str : command => do
  let k ← IO.ofExcept (← Kore.parseFile path.getString)
  let .ok d := Parse.parseWith Parse.ruleOfUncut k | throwError "cannot read positive instances"
  let name := (← getCurrNamespace) ++ id.getId
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type := mkConst ``Definition, value := definitionExpr d,
    hints := .regular 0, safety := .safe }

end KcoreTests.SetVariableInstances
