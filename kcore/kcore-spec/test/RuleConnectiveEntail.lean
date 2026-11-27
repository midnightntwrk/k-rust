import KcoreSpec.TieCheck
import KcoreSpec.Kore.Build

namespace RuleConnectiveTest
open KCore KoreAML RuleEntail

private def B := srt "Bool"
private def text (hook : String) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.hookedSort ⟨⟨⟨"SortBool"⟩⟩, [], [attrStr "hook" hook]⟩], []⟩]⟩

private def rewrite (lhs rhs : Kore.Pattern) : Item :=
  trAxiom [] [] ⟨0, "kernel", ⟨[], .rewrites B lhs rhs, []⟩⟩

private def eqTrue (b : Bool) : Kore.Pattern :=
  .equals B B (dv "Bool" (toString b)) (dv "Bool" "true")

private def expect (name : String) (p : Bool) : IO Unit :=
  unless p do throw (IO.userError name)

#eval show IO Unit from do
  let k := text "BOOL.Bool"
  let empty := Kore.Pattern.and B [.top B, eqTrue false]
  let guarded := rewrite (.and B [.top B, .ceil B B empty]) empty
  expect "impossible requirement" (ruleEntailed k (rewrite empty (.bottom B)))
  expect "definedness of impossible result" (ruleEntailed k guarded)
  expect "inhabited requirement" (!ruleEntailed k (rewrite (eqTrue true) (.bottom B)))
  expect "empty result without a definedness guard" (!ruleEntailed k (rewrite (.top B) empty))
  expect "sort without Bool laws" (!ruleEntailed (text "INT.Int") guarded)

end RuleConnectiveTest
