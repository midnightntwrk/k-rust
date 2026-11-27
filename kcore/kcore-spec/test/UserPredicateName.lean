import KcoreSpec.Parse

namespace KCore.UserPredicateName

open Parse KoreAML

/-- A declaration read as the text's own goes through the ordinary production reader,
which uses the written equations, unless it is a clauseless parameter or an overload. -/
theorem mem_prodSyms_of_user {E : Env} {l : List Kore.Sentence} {s : Kore.SentenceSymbol}
    (hm : .symbol s ∈ l) (hr : isReadIn (scanCtx l) (.symbol s) = true)
    (hu : scanUserSym (scanCtx l).generated.contains (.symbol s) = some s)
    (hc : s.symbol.ident.ident.name ∉ E.clauseless)
    (ho : s.symbol.ident.ident.name ∉ E.ovlNames) :
    s ∈ prodSyms (scan l) E := by
  have hs : s ∈ (scan l).userSyms :=
    List.mem_filterMap.mpr ⟨_, List.mem_filter.mpr ⟨hm, hr⟩, hu⟩
  simp [prodSyms, hs, hc, ho]

private def decl := symbolDecl "LblisWidget" ["K"] "Bool" [attr "function"]
private def sortDecl : Kore.Sentence := .sort ⟨⟨⟨"SortWidget"⟩⟩, [], []⟩
private def userNames (l : List Kore.Sentence) := (scan l).userSyms.map (·.symbol.ident.ident.name)
private def generatedNames (l : List Kore.Sentence) := (scan l).genSyms.map (·.symbol.ident.ident.name)

-- The symbol can precede its sort declaration. Only the sort declaration changes the reading.
#guard userNames [decl] == ["LblisWidget"] && (generatedNames [decl]).isEmpty
#guard (userNames [decl, sortDecl]).isEmpty && generatedNames [decl, sortDecl] == ["LblisWidget"]
#guard (declaredSortNames (scanText [])).contains "KItem"
#guard !genEqnFn (scan [decl]) "LblisWidget" && genEqnFn (scan [decl, sortDecl]) "LblisWidget"

-- MInt has a registry slot but no predicate. Without a declaration of MInt,
-- this function belongs to the text even during the scan, before it receives a number.
private def isMint := symbolDecl "LblisMInt" ["K"] "Bool" [attr "function"]
#guard userNames [isMint] == ["LblisMInt"] && (generatedNames [isMint]).isEmpty
#guard !isNoPredName { Names.empty with cellText := some (scanText []) } "LblisMInt"

end KCore.UserPredicateName
