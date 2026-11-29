import KcoreSpec.EquationExclusion

namespace KCore.EquationPriorityGuard

open KoreAML Parse

private def names : Names := { sorts := [], syms := [] }
private def boolSort := srt "Bool"
private def a := evar "VarA" boolSort
private def b := evar "VarB" boolSort
private def clause : Clause :=
  { vars := [Srt.bool, Srt.bool], pats := [.var 0, .var 1], req := none, rhs := .var 0, ens := none }

private def excluded (binders : List Kore.EVar) (pats : List Kore.Pattern) : Kore.Pattern :=
  binders.foldr (.exist R) (.and R [
    .equals boolSort R (.var (.evar a)) (.dv boolSort "true"), argsConj 0 (["Bool", "Bool"].zip pats)])

-- Binding order differs from argument order. The requires tests the second argument.
#guard match excludedAt names clause (excluded [a, b] [.var (.evar b), .var (.evar a)]) with
  | .ok (.equals _ (.var 1) (.dv _ (.bool true))) => true
  | _ => false

-- A repeated pattern variable tests the diagonal. Its witness is bound past both clause variables.
#guard match excludedAt names clause (excluded [a] [.var (.evar a), .var (.evar a)]) with
  | .ok (.ex _ (.and (.equals _ (.var 2) _) (.and (.mem _ (.var 0) (.var 2)) (.mem _ (.var 1) (.var 2))))) => true
  | _ => false

-- An unbound pattern variable cannot become an existential witness.
#guard (excludedAt names clause (excluded [a] [.var (.evar a), .var (.evar b)])).isOk == false

-- A binder shadowing an input cannot be eliminated as a match on that input.
example : exclusionArgsOK [ev "X0" boolSort, ev "X1" boolSort]
    (excluded [evar "X0" boolSort] [ev "X0" boolSort, ev "X0" boolSort]) = false := by
  decide +kernel

-- Both frontends write an unconditional sibling's disjunct beside one literal pattern.
-- The reader must install that negative premise on the clause of rank 200.
#eval show IO Unit from do
  for path in ["f2-examples/fprio-refused.kore", "f2-examples/fprio-refused.kompile.kore"] do
    let .ok k := Kore.parseDefinition (← IO.FS.readFile path) | throw <| IO.userError path
    let .ok d := Parse.parse k | throw <| IO.userError s!"reader refused {path}"
    unless d.sem.fns.any (fun f => f.clauses.any fun cl => cl.prio == 200 &&
        match cl.pre with | .not (.or .top _) | .not (.or _ .top) => true | _ => false) do
      throw <| IO.userError s!"missing written exclusion in {path}"

-- An unread equation may have any natural rank. The rank of a lone equation has no effect.
#eval show IO Unit from do
  let n : Names := { sorts := [], syms := ["Lbltest"] }
  let eqn := fun (attrs : List Kore.AppPattern) =>
    (⟨"Lbltest", [], none, none, .dv boolSort "true", attrs, none, false⟩ : RawEqn)
  let read := fun eqs => fnFrom n "" none eqs (pure []) "Lbltest" none [] "Bool" noLoc false
  -- The empty string is unread as a rank. The presentation's digit fold still gives zero.
  for (spelling, explicit) in [("", some 0), ("-1", none), ("+5", none)] do
    let e := eqn [attrStr "priority" spelling]
    unless (Spec.numOf e.attrs matches .unread _) && eqnPrio e == (explicit, explicit.getD 50) do
      throw (IO.userError s!"unexpected presentation of priority {repr spelling}")
    unless (read [e]).isOk do
      throw (IO.userError "a lone unread rank must not change the premise")
    for pair in [[e, eqn []], [eqn [], e]] do
      let .error problem := read pair | throw (IO.userError "equations ordered by an unstated rank")
      unless problem.reason == .priorityConflict do throw (IO.userError problem.detail)
    let owise := eqn (attr "owise" :: e.attrs)
    for eqs in [[owise], [owise, eqn []]] do
      let .error problem := read eqs | throw (IO.userError "owise with an unread equation number")
      unless problem.reason == .owisePriority do throw (IO.userError problem.detail)

end KCore.EquationPriorityGuard
