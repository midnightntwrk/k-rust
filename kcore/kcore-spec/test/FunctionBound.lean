import KcoreSpec.FunctionBound

namespace KCore.FunctionBoundTest

private def declarations := "[]\nmodule M\n" ++
  "sort SortS{} []\n" ++
  "symbol f{}() : SortS{} [function{}()]\n" ++
  "hooked-symbol g{R}(R) : R [function{}()]\n" ++
  "symbol a{}() : SortS{} [functional{}()]\n" ++
  "symbol b{}() : SortS{} [total{}()]\n" ++
  "symbol c{}() : SortS{} [function{}(\"x\")]\n" ++
  "symbol d{}() : SortS{} [function{SortS{}}()]\nendmodule []"

-- Both declaration keywords contribute one item. The bound at g keeps R as its argument
-- and result sort and introduces a separate predicate sort, even at this parameter name.
#guard (Kore.parseDefinition declarations).toOption.any fun k =>
  let ds := (Spec.symDecls k).filter Spec.hasFunctionBound
  ds.map (·.name) == ["f", "g"] && (Spec.functionBoundItems k).length == 2 &&
  ds.any fun d => match (Spec.functionBoundAxiom d).sortVars, (Spec.functionBoundAxiom d).pattern with
    | [r, p], .implies (.var q) (.and _ [.in (.var s) _ _ (.app f [.var t] [_]), .in ..])
        (.equals (.var u) _ _ _) =>
      f.ident.name == "g" && r != p && r == q && [s,t,u].all (· == p)
    | _, _ => false

end KCore.FunctionBoundTest
