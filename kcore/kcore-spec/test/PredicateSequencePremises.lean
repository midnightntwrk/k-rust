import KcoreSpec.TieCheck

open KCore KoreAML

/- The generated positive and user negative isFoo equations both test a sequence.
The two sequence constructors' functional sentences come from the free-sequences reading. -/
#eval show IO Unit from do
  let path := "test/fixtures/kk-t344-pred-user-equation-false/definition.kore"
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile path))
  let names := [Sym.symbol "kseq", .symbol "dotk"]
  let rows := (Spec.eqSpec k).filterMap fun (_, ax) => do
    let .implies _ pre (.equals _ _ (.app f _ _) (.and _ [.dv _ value, .top _])) := ax.pattern | none
    guard (f.ident.name == "LblisFoo")
    let syms := psymsByAcc (Spec.readingItem k "" { ax with pattern := pre }).pat
    guard (names.all syms.contains)
    return value
  unless rows.contains "true" && rows.contains "false" do
    throw (IO.userError "expected opposite predicate values with sequence guards")
  for ad in Spec.keptAxioms k do
    let syms := psymsByAcc (Spec.axiomItem k ad).pat
    if names.any syms.contains then throw (IO.userError "unexpected kept sequence axiom")
  let laws := (Spec.seqAxioms k).take 2
  unless laws.length == 2 do throw (IO.userError "expected two sequence functionality sentences")
  for ax in laws do
    if TieCheck.certify1 (Spec.specSentences k ++ Spec.convSentences k) (Spec.readingItem k "" ax).pat then
      throw (IO.userError "sequence functionality is now certified from bare specFull")
