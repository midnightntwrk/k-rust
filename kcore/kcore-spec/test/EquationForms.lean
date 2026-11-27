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

private def binderText (written : Kore.Pattern) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩, symbolDecl "h" ["S"] "S" [attr "function"],
    eqn args written (.top S)], []⟩]⟩

#eval show IO Unit from do
  let x := evar "x" S
  let k := binderText (.exist S x arg)
  unless rhsEntailed k (item (eqn args arg (.top S))) do throw (IO.userError "unused binder")
  let k := binderText (.exist S (evar "v" S) arg)
  if rhsEntailed k (item (eqn args arg (.top S))) then throw (IO.userError "captured argument")
  let bound := Kore.Pattern.exist S x (.and S [ev "x" S, .top S])
  unless rhsEntailed k (item (eqn args bound (.top S))) do throw (IO.userError "shadowed argument")

#eval show IO Unit from do
  let x := ev "x" S
  let y := ev "y" S
  let test := Kore.Pattern.equals S S x arg
  let written := Kore.Pattern.or S [arg, .exist S (evar "x" S) (.and S [x, test])]
  let k := binderText written
  let left := Kore.Pattern.in S S y arg
  let right := Kore.Pattern.and S [.in S S y x, test]
  let ex := fun p => Kore.Pattern.exist S (evar "x" S) p
  let witness := fun p => Kore.Pattern.exist S (evar "y" S) (.and S [y, .top S, p])
  for rhs in [witness (.or S [left, ex right]), ex (witness (.or S [left, right]))] do
    unless rhsEntailed k (item (eqn args rhs (.top S))) do throw (IO.userError "bound union alternative")
  if rhsEntailed k (item (eqn args (witness (ex right)) (.top S))) then
    throw (IO.userError "lost free alternative")

end EquationFormsTest
