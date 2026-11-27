import KcoreSpec.TieCheck

open KCore

/- Both sort keywords can declare a hookless token. Parameters, a hook or a missing marker
put the declaration outside the reading. The text contains no literal occurrences. -/
#eval show IO Unit from do
  let k ← IO.ofExcept (Kore.parseDefinition "[] module TOKENS
    sort SortKConfigVar{} [hasDomainValues{}()]
    hooked-sort SortT{} [hasDomainValues{}()]
    sort SortPlain{} []
    sort SortHook{} [hasDomainValues{}(), hook{}(\"STRING.String\")]
    hooked-sort SortParam{A} [hasDomainValues{}()]
    sort SortArg{} [hasDomainValues{}(\"arg\")]
    endmodule []")
  unless Spec.hooklessTokenSorts k == [KoreAML.srt "KConfigVar", KoreAML.srt "T"] do
    throw (IO.userError "wrong scope for the hookless token sentences")
  let c : Semantics :=
    { lib := { tokenSorts := [nRegSorts] }, sortNames := ["T"], symNames := [],
      userSorts := [], ctors := [], fns := [], userSubsorts := [], pgmSort := Srt.k, rules := [] }
  unless TieCheck.claimedTokenSorts k c == [Srt.kconfigVar, nRegSorts] &&
      !TieCheck.tokenReadingOK [] k c && TieCheck.tokenReadingOK [.tokenDistinctElements] k c do
    throw (IO.userError "token selection did not track the two declared sorts")
  let empty ← IO.ofExcept (Kore.parseDefinition "[] module NO-TOKENS endmodule []")
  unless TieCheck.tokenReadingOK [] empty c do
    throw (IO.userError "empty scope required a token reading")
