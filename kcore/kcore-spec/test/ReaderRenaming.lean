import KcoreSpec.Parse

namespace KCore.ReaderRenaming

open KoreAML

private def flag : Kore.Sentence :=
  .hookedSort ⟨⟨⟨"SortFlag"⟩⟩, [], [attrStr "hook" "BOOL.Bool", attr "hasDomainValues"]⟩

private def names (ss : List Kore.Sentence) : Parse.Names :=
  let scanned := Parse.scan ss
  { sorts := scanned.plainSorts, syms := [], carriers := scanned.carriers }

/- A domain value takes its literal from the declared carrier and keeps its own sort number. -/
#guard match Parse.term (names [flag]) [] (dv "Flag" "false") with
  | .ok (.dv s (.bool false), []) => s == nRegSorts
  | _ => false

private def plainFlag : Kore.Sentence := .sort ⟨⟨⟨"SortFlag"⟩⟩, [], []⟩

-- The empty right side of an equation needs a value of the result sort. Only the
-- carrier declaration licenses the Boolean placeholder, written at Flag.
#guard Parse.eqnPlaceholder (names [flag]) [] 0 (.bottom (srt "Flag")) == some (dv "Flag" "false")
#guard Parse.eqnPlaceholder (names [.sort ⟨⟨⟨"SortFlag"⟩⟩, [], [attrStr "hook" "BOOL.Bool"]⟩])
    [] 0 (.bottom (srt "Flag")) == some (dv "Flag" "false")
#guard (Parse.eqnPlaceholder (names [plainFlag]) [] 0 (.bottom (srt "Flag"))).isNone

-- Shadowing the spelling Bool supplies no literal. A hook still identifies its
-- carrier even when the text owns the carrier's spelling.
#guard (Parse.litValue? { Parse.Names.empty with sorts := ["Bool"] } "Bool").isNone
#guard Parse.litValue? { Parse.Names.empty with sorts := ["Bool", "Flag"],
    carriers := [("Flag", "Bool")] } "Flag" == some (dv "Flag" "false")

private def predicate := symbolDecl "LblisFlag" ["K"] "Bool" [attr "function"]

-- The same declaration belongs to the user when Flag is absent, and to the
-- generated predicates when Flag is declared, even after the symbol.
private def predicateClasses (ss : List Kore.Sentence) : List String × List String :=
  let scan := Parse.scan ss
  (scan.userSyms.map (·.symbol.ident.ident.name), scan.genSyms.map (·.symbol.ident.ident.name))

#guard predicateClasses [predicate] == (["LblisFlag"], [])
#guard predicateClasses [predicate, plainFlag] == ([], ["LblisFlag"])
#guard predicateClasses [symbolDecl "LblisFlag" ["Flag"] "Bool" [attr "function"], plainFlag] ==
  (["LblisFlag"], [])

end KCore.ReaderRenaming
