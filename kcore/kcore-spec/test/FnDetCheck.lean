import KcoreSpec.CoreDecide
import KcoreSpec.FnDetCheck
import KcoreSpec.ModelFnDetWitness
import KcoreSpec.ParseCmd
import TieCount

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.Det.Test

/-- The free guard variable may affect whether the clause applies. -/
private def guarded : Clause :=
  { vars := [Srt.int, Srt.bool], pats := [.var 0], req := some (.var 1),
    rhs := .var 0, ens := none }

example : resultFixed guarded = true := rfl
example : resultFixed { guarded with ens := some (.var 1) } = false := rfl
example : resultFixed { guarded with rhs := .var 1 } = false := rfl

/-- Only a binder or a fixed argument may supply the existential instance's variables. -/
private def boundResult : Clause :=
  { vars := [Srt.int, Srt.int], pats := [.var 0], req := none, rhs := .var 1,
    ens := none, exs := [1] }

example : instancesFixed boundResult = true := rfl
example : instancesFixed { boundResult with vars := boundResult.vars ++ [Srt.int] } = false := rfl
example : instancesFixed { boundResult with rhs := .var 2 } = false := rfl

-- An existing fixture with an unbound guard variable and an owise equation.
definition_of defn from "f2-examples/e2-clause-genless-wit.kompile.kore"

set_option maxHeartbeats 4000000 in
example : FnDet defn.sem := fnDet_of_check (by decide_cheap) (by decide +kernel)

/-- Check the FnDet field the table writes for a parsed fixture. -/
private def checkRow (path expected : String) : IO Unit := do
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile path))
  let .ok d := Parse.parse k | throw (IO.userError s!"reader refused {path}")
  let report := Lean.Json.mkObj (TieCount.hypothesisReport k d.sem true)
  let fields ← IO.ofExcept (report.getObjVal? "hypotheses" >>= (·.getObjVal? "FnDet"))
  let status ← IO.ofExcept (fields.getObjValAs? String "status")
  let discharged ← IO.ofExcept (fields.getObjValAs? Bool "discharged")
  unless status == expected && discharged == (expected == "proved") do
    throw (IO.userError s!"{path}: expected FnDet {expected}, got {fields.compress}")

#eval checkRow "f2-examples/e2-clause-genless-wit.kompile.kore" "proved"
#eval checkRow "f2-examples/owisene.kompile.kore" "open"

section
open FnDetWitness

/-- At a common match the first clause returns one and the failed ensures
of the second clause witnesses an undefined result. -/
private def conflicting : Semantics :=
  { c with fns := [{ aFn with clauses := [aCl1, { aCl1 with ens := some (.dv Srt.bool (.bool false)) }] }] }

example : ¬ FnDet conflicting :=
  CExec.not_fnDet_of_conflictAt (by decide_cheap) (fuel := 12) (f := A) (vs := [int 0])
    (rs := (some one, none)) (by kernel_rfl)

end

end KCore.Det.Test
