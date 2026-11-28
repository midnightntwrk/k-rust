import KcoreSpec.EquationPremiseMatch

namespace EquationPremiseTest
open KCore KoreAML

private def arg := srt "S"
private def x (name : String) := ev name arg
private def member (a b : String) := Kore.Pattern.in arg R (x a) (x b)

private def testAt (p : Option String) (v : String) : Kore.Pattern :=
  match p with
  | some name => .equals (srt "Bool") R (ap name [x v]) (dv "Bool" "true")
  | none => .top R

private def own (p : Option String) (input patternVar : String) : Kore.Pattern :=
  .and R [testAt p patternVar, .and R [member input patternVar, .top R]]

private def written (p : Option String) (input binder : String) : Kore.Pattern :=
  .not R (anyOf [.exist R (evar binder arg) (own p input binder)])

private def bound (vars : List String) (body : Kore.Pattern) : Kore.Pattern :=
  vars.foldr (fun v => .exist R (evar v arg)) body

private def check (sortName : String) (src dst : Kore.Pattern) (right right' : Kore.Pattern)
    (expected : Bool) (label : String) : IO Unit := do
  let eq := fun pre rhs => equationAx "f" [sortName] sortName pre rhs (.top (srt sortName)) []
  let get := fun sentence => do
    let .axiom ax := sentence | none
    RhsEntail.equation? (trAxiom [] [] ⟨0,"equation",ax⟩).pat
  let some s := get (eq src right) | throw <| IO.userError "source decode"
  let some t := get (eq dst right') | throw <| IO.userError "clause decode"
  unless RhsEntail.premiseMatch (fun n => n == "Sort" ++ sortName || n == "SortBool") s t == expected do
    throw <| IO.userError label

#eval show IO Unit from do
  for pred in [none, some "positive"] do
    let guarded := Kore.Pattern.and R [written pred "X0" "G", own none "X0" "Y"]
    let direct := Kore.Pattern.and R [own none "X0" "V", .not R (testAt pred "V")]
    let zero := ap "zero" []
    -- A clause carrying its written exclusion, including the tied-rank case.
    check "S" guarded direct zero zero true "written exclusion"
    check "S" guarded (own none "X0" "V") zero zero false "missing written exclusion"
    -- The numerical competitor itself carries a written exclusion. Its argument
    -- and its pattern variable are separate witnesses, in either quantifier order.
    let c := Kore.Pattern.and R [written pred "U" "G", own none "U" "Y"]
    let lowered := bound ["W"] (.and R [own none "X0" "W", .not R (testAt pred "W")])
    let target := Kore.Pattern.and R [.not R (anyOf [lowered]), own pred "X0" "V"]
    for bs in [["U","Y"],["Y","U"]] do
      let comp := bound bs (.and R [c, member "X0" "U"])
      let restricted := Kore.Pattern.and R [own pred "X0" "X", .not R comp]
      check "S" restricted target (x "X") (x "V") true "restricted equation"
    if pred.isSome then
      let wrongArg := bound ["U","Y"] (.and R [c, member "Y" "U"])
      check "S" (.and R [own pred "X0" "X", .not R wrongArg]) target (x "X") (x "V")
        false "unrelated competitor argument"

#eval show IO Unit from do
  let b := srt "Bool"
  let lit := dv "Bool" "true"
  let p := ev "B" b
  let q := ap "q" [p]
  let eq := fun a => Kore.Pattern.equals b R a lit
  let args := argsConj 0 [("Bool", p)]
  let dst := Kore.Pattern.and R [eq p, args]
  check "Bool" (.and R [eq (.and b [p,lit]),args]) dst lit lit true "reflexive conjunct"
  let src := Kore.Pattern.and R [eq (.and b [p,.and b [lit,q]]),args]
  check "Bool" src (.and R [dst,eq q]) lit lit true "second premise"
  check "Bool" src dst lit lit false "missing second premise"
  check "Bool" src (.and R [dst,eq q]) lit (dv "Bool" "false") false "changed conclusion"

#print axioms RhsEntail.premiseMatch_sound

end EquationPremiseTest
