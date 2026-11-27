import KcoreSpec.Parse
import KcoreSpec.TieCheck

open KCore

/- Exercise the forward check on the same parsed semantics and readings as tiecount. -/
#eval show IO Unit from do
  for id in ["t190-eq-ens-total", "t191-eq-rhs-unbound-var",
      "t340-hook-eq-values", "t351-unbound-empty-sort"] do
    let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile s!"test/fixtures/kk-{id}/definition.kore"))
    let .ok d := Parse.parse k | throw (IO.userError s!"{id}: unexpected reader refusal")
    unless NoModelCheck.contradiction k do throw (IO.userError s!"{id}: missing contradiction")
    if TieCheck.tieCheck [.ctorNoConfusion, .functionalAttr, .ctorsForSort, .tokenDistinctElements] [.appliedRuleBlocks] k d.sem then
      throw (IO.userError s!"{id}: accepted")

/- An idempotency sentence at an arbitrary symbol name. The diagonal value at 1
distinguishes subtraction from maximum. -/
#eval show IO Unit from do
  for (hook, conflict) in [("INT.sub", true), ("INT.max", false)] do
    let src := "[] module IDEM hooked-sort SortInt{} [hook{}(\"INT.Int\")] " ++
      "hooked-symbol op{}(SortInt{},SortInt{}) : SortInt{} [function{}(), hook{}(\"" ++ hook ++ "\")] " ++
      "axiom{R} \\equals{SortInt{},R}(op{}(X:SortInt{},X:SortInt{}), X:SortInt{}) [idem{}()] endmodule []"
    let k ← IO.ofExcept (Kore.parseDefinition src)
    unless NoModelCheck.contradiction k == conflict do throw (IO.userError s!"unexpected verdict on {hook}")
