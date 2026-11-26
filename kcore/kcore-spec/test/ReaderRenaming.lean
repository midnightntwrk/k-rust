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

end KCore.ReaderRenaming
