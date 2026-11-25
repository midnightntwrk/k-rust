import KcoreSpec.TieCheck

namespace KCore.TieCheck

private def isDetached (f : Sym) (decl : String) : Option Bool := do
  let k ← (Kore.parseDefinition ("[]\nmodule HOOK-NAMES\n" ++ decl ++ "\nendmodule []")).toOption
  pure ((detSyms k).contains f)

-- An occupied name stays available to the text's own arity and equations.
#guard isDetached kIte "symbol Lblite{S,T}(S) : T [function{}()]" == some false
#guard isDetached intAdd ("symbol " ++ regSymNames.getD intAdd "" ++ "{S}(S) : S []") == some false
#guard isDetached intAdd ("hooked-symbol " ++ regSymNames.getD intAdd "" ++
  "{S}(S) : S [hook{}(\"INT.sub\")]") == some false
#guard isDetached intAdd "" == some true

end KCore.TieCheck
