import KcoreSpec.RhsEntail
import KcoreSpec.Kore.Build

namespace EquationFormsTest
open KCore KoreAML RhsEntail

private def S := srt "S"
private def arg := ev "v" S
private def args := KCore.premise ["S"] none [arg]
private def alt (f : String) := ap f [arg]
private def eqn (pre rhs post : Kore.Pattern) :=
  equationAx "h" ["S"] "S" pre rhs post []

private def unionText (hasFunctional : Bool) : Kore.Definition :=
  let decls := ["h","l","r"].map fun n => symbolDecl n ["S"] "S" [attr "function"]
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩,
    .hookedSort ⟨⟨⟨"SortBool"⟩⟩, [], [attrStr "hook" "BOOL.Bool"]⟩] ++ decls ++
    (if hasFunctional then [functionalAx "h" ["S"] "S"] else []) ++
    [eqn args (.or S [alt "l", alt "r"]) (.top S)], []⟩]⟩

private def item (s : Kore.Sentence) : Item :=
  match s with
  | .axiom ax => trAxiom [] [] ⟨0, "kernel", ax⟩
  | _ => ⟨"", "", [], .bottom⟩

private def defined (f : String) := Kore.Pattern.ceil S R (alt f)

#eval show IO Unit from do
  for n in ["l", "r"] do
    let pre := Kore.Pattern.and R [args, defined n]
    let selected := item (eqn pre (alt n) (.top S))
    unless rhsEntailed (unionText true) selected do throw (IO.userError s!"missing defined branch {n}")
    if rhsEntailed (unionText false) selected then throw (IO.userError "selected from a many-valued union")
  let neither := Kore.Pattern.and R [.not R (defined "l"), .not R (defined "r")]
  let empty := Kore.Pattern.equals (srt "Bool") S (dv "Bool" "false") (dv "Bool" "true")
  unless rhsEntailed (unionText false) (item (eqn (.and R [args, neither]) (alt "l") empty)) do
    throw (IO.userError "missing empty union")

end EquationFormsTest
