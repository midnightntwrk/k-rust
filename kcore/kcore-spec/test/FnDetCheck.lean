import KcoreSpec.CoreDecide
import KcoreSpec.FnDetCheck
import KcoreSpec.ParseCmd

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

example : FnDet defn.sem := fnDet_of_check (by decide_cheap) (by decide +kernel)

end KCore.Det.Test
