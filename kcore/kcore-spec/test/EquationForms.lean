import KcoreSpec.TieCheck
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
  let leftOnly := Kore.Pattern.and R [args, defined "l"]
  if rhsEntailed (unionText true) (item (eqn leftOnly (alt "r") (.top S))) then
    throw (IO.userError "selected the untested disjunct")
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

private def predPrem (p : Kore.Pattern) := KoreAML.premise ["S"] [p]
private def inject (p : Kore.Pattern) := ap "wrap" [p]
private def predClause (pre : Kore.Pattern) (result : Bool) (attrs : List Kore.AppPattern) :=
  equationAx "pred" ["S"] "Bool" pre (dv "Bool" (toString result)) (.top (srt "Bool")) attrs

private def predExample (innerSort : String) : Kore.Definition × Item := Id.run do
  let x := ev "x" S
  let y := ev "y" S
  let pair := ap "pair" [x, y]
  let bind := fun n => Kore.Pattern.exist R (evar n S)
  let base := predPrem (ev "u" S)
  let inSort := predPrem (inject x)
  let instanceOfSort := predPrem (inject pair)
  let guarded := fun branches => Kore.Pattern.and R [.not R (anyOf branches), base]
  let ex := bind "x" inSort
  let other := bind "x" (bind "y" instanceOfSort)
  let decls := [Kore.Sentence.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩, .sort ⟨⟨⟨"SortBool"⟩⟩, [], []⟩,
    symbolDecl "pair" ["S","S"] innerSort [], symbolDecl "wrap" ["S"] "S" [],
    symbolDecl "pred" ["S"] "Bool" [attr "function"]]
  return (⟨[], [⟨⟨⟨"M"⟩⟩, decls ++ [predClause (guarded [ex,other]) false [attr "owise"],
    predClause inSort true [], predClause instanceOfSort true []], []⟩]⟩,
    item (predClause (guarded [ex]) false []))

#eval show IO Unit from do
  let (k, goal) := predExample "S"
  unless OwiseEntail.owiseEntailed k goal do throw (IO.userError "missing constructor instance")
  let (k, goal) := predExample "Bool"
  if OwiseEntail.owiseEntailed k goal then throw (IO.userError "instance has wrong result sort")

private def setExample (setOnRight : Bool) : Kore.Definition × Item := Id.run do
  let set : Kore.Pattern := .var (.svar ⟨⟨⟨"@set"⟩⟩, S⟩)
  let result := if setOnRight then set else ap "one" []
  let clause := fun ps => equationAx "f" ["S", "S"] "S" (KoreAML.premise ["S", "S"] ps) result (.top S) []
  let decls := [Kore.Sentence.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩, symbolDecl "one" [] "S" [],
    symbolDecl "f" ["S", "S"] "S" [attr "function"]]
  return (⟨[], [⟨⟨⟨"M"⟩⟩, decls ++ [clause [set, set]], []⟩]⟩,
    item (clause [ev "x" S, ev "y" S]))

private def blocked (sameBinder : Bool) :=
  let x := ev "x" S
  let y := ev "y" S
  let pre := fun a b => KoreAML.premise ["S", "S"] [a,b]
  let bind := fun n => Kore.Pattern.exist R (evar n S)
  let excluded := if sameBinder then bind "x" (pre x x) else bind "x" (bind "y" (pre x y))
  let guard := Kore.Pattern.and R [.not R (anyOf [excluded]), pre x y]
  item (equationAx "f" ["S", "S"] "S" guard (ap "two" []) (.top S) [])

#eval show IO Unit from do
  let (k, target) := setExample false
  unless rhsEntailed k target do throw (IO.userError "one set may contain two arguments")
  let (k, target) := setExample true
  if rhsEntailed k target then throw (IO.userError "set escapes to the conclusion")
  unless OwiseEntail.vacuousEquation (blocked false) do throw (IO.userError "two independent witnesses")
  if OwiseEntail.vacuousEquation (blocked true) then throw (IO.userError "diagonal has off-diagonal points")

end EquationFormsTest
