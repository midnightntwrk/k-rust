import KcoreSpec.Parse
import KoreParser.Parser

open KCore KCore.Parse

/- Use the place-flip fixture's configuration and initializers. Vary only the declarations
   presented to `presParts`, so the missing declaration reaches this stage of the reader. -/
private def readVariants (m : Kore.Module) : Rd (Presentation × Rd Presentation) := do
  let S := scan m.sentences
  let E ← envOf m S
  let prods := prodsOf S E (← (prodSyms S E).mapM (symProd E S.eqs))
  let rules ← S.rewrites.mapM (ruleOf E.N E.src)
  let core ← coreOf S E prods rules
  let cp ← cellPartsOf S E core
  let read := fun syms => presParts m { S with syms } E prods rules core cp
  -- Removing the <k> declaration forces the reader past its preferred cell.
  let placeless := (S.syms.filter (·.symbol.ident.ident.name != "Lbl'-LT-'k'-GT-'")).map fun s =>
    if hasKey s.attributes .cell then { s with attributes := s.attributes.filter (!isPlaceAttr ·) } else s
  let p ← read placeless
  -- Keep the cell labels and attributes but give their declarations a non-cell result sort.
  let unmatched := placeless.map fun s =>
    if hasKey s.attributes .cell then { s with sort := KoreAML.srt "Int" } else s
  return (p, read unmatched)

#eval show IO Unit from do
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile "test/place/peano.kore"))
  let some m := k.modules.getLast? | throw (IO.userError "missing fixture module")
  let (p, unmatched) ← IO.ofExcept ((readVariants m).mapError fun f => s!"{repr f.reason} ({f.detail})")
  unless p.configLoc = noLoc && p.configSource.isEmpty do
    throw (IO.userError s!"unexpected configuration place {repr p.configLoc}, {repr p.configSource}")
  match unmatched with
  | .error ⟨.configuration, "KCell", .unset⟩ => pure ()
  | .error f => throw (IO.userError s!"unexpected refusal {repr f.reason} ({f.detail})")
  | .ok _ => throw (IO.userError "accepted a configuration without a matching cell declaration")
