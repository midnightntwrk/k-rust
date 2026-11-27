import KcoreSpec.ClosureMatch
import KcoreSpec.Kore.Print

open KCore KCore.ClosureEntail KoreAML

/-- Print the two closure sentences and the specific checks made by the closure matcher.
Pass a kompiled definition as an argument. The gate uses the applied-blocks reading. -/
def diagnoseClosure (path : String) : IO Unit := do
  let .ok k := Kore.parseDefinition (← IO.FS.readFile path)
    | throw (IO.userError s!"cannot parse KORE in {path}")
  let .ok d := Parse.parse k | throw (IO.userError s!"reader refused {path}")
  let c := d.sem
  let C := srtOf c topCellSort
  let rs := Spec.rules k
  let some ax := Spec.closureAxiom? rs .appliedBlocks C | throw (IO.userError "closure unformed")
  let .var (.evar Y) := Spec.closureY rs C | throw (IO.userError "closure variable missing")
  let t := tableOf [] ax.pattern
  IO.println s!"spec: {Kore.Printer.pattern ax.pattern}"
  IO.println s!"Γ: {Print.item (Faithful.stepClosureItem c)}"
  IO.println s!"gates={gates [.appliedRuleBlocks] k c} match={topMatch k c} ground={Spec.groundSort k.sortDecls C} free={(freeOf [] ax.pattern).eraseDups == [evarKey Y]} sort={sortOf k.symbolDecls ax.pattern == some C} Ysort={Y.sort == C}"
  for r in rs.filter (Spec.reaches · C) do
    let .ok cs := Spec.ruleState rs r | throw (IO.userError "priority unresolved")
    let some g := Spec.guardedLhs? .appliedBlocks r cs | throw (IO.userError "guard unformed")
    let ee := [(t.ev (evarKey Y), closureVar c)]
    let indices := fun guard =>
      let sd := specDisjunct t k.aliasNames (Spec.freeEVars r.ad.ax.pattern) guard Y r.rhs
      (closureDisjuncts c).zipIdx.filterMap fun (gd, i) =>
        if Rename.renLe TieAlpha.acFuel ee [] sd gd then some i else none
    let withBottom := if cs.isEmpty || (trSort t r.sort).isFreeEvar topVar then []
      else indices (guardWithBottom r cs)
    IO.println s!"sentence {r.ad.index}, competitors={cs.length}, written={indices g}, withBottom={withBottom}"

/-- Inspect each named definition in argument order. -/
def main (paths : List String) : IO Unit := do
  for path in paths do
    IO.println path
    diagnoseClosure path
