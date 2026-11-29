import KcoreSpec.ParseCmd
import KcoreSpec.ReadRuleConn

/-! The literal equality mutant of a predicate-valued requires.
These fixtures tie the raw kompile sentence to the theory in which the predicate
must equal the singleton true. At Bool that equality is always false. -/

open Lean Elab Command KCore

namespace KcoreTests.LiteralRequires

private def literalRule (n : Parse.Names) (src : String) (a : Kore.Axiom) : Parse.Rd (Rule × RulePres) := Id.run do
  if let .rewrites s (.and t [l, .equals b out q truth]) r := a.pattern then
    if Parse.isPred q && truth == .dv b "true" && b == KoreAML.srt "Bool" then
      return Parse.ruleOf n src
        { a with pattern := .rewrites s (.and t [l, .equals b out (.dv b "false") truth]) r }
  return Parse.ruleOf n src a

elab "literal_requires_definition " id:ident " from " path:str : command => do
  let k ← IO.ofExcept (← Kore.parseFile path.getString)
  let .ok d := Parse.parseWith literalRule k | throwError "literal requires fixture refused"
  let name := (← getCurrNamespace) ++ id.getId
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type := mkConst ``Definition, value := definitionExpr d,
    hints := .regular 0, safety := .safe }

end KcoreTests.LiteralRequires
