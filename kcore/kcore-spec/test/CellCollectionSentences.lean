import KcoreSpec.Spec
import KoreParser.Parser

open KCore.Spec

namespace CellCollectionSentences

private def text (domain : String) (args : List Kore.KSort) (instanceArgs : List Kore.KSort)
    (hasParent : Bool := true) : Kore.Definition := Id.run do
  let S := namedSort "Y"
  let sym (n : String) (ss : List Kore.KSort) (r : Kore.KSort) (attrs : List Kore.AppPattern) :=
    Kore.Sentence.symbol ⟨⟨⟨⟨⟨n⟩⟩, []⟩⟩, ss, r, attrs⟩
  let attr (n : String) (xs : List Kore.Pattern) : Kore.AppPattern := ⟨⟨⟨n⟩⟩, [], xs⟩
  let hook (n : String) := attr "hook" [.string (domain ++ "." ++ n)]
  let dom := if domain == "MAP" then "Map" else if domain == "SET" then "Set" else "List"
  let sort := Kore.Sentence.hookedSort ⟨⟨⟨"Y"⟩⟩, [],
    [hook dom, attr "element" [app0 "e" []], attr "unit" [app0 "u" []], attr "concat" [app0 "f" []]]⟩
  let syms := [sym "inst" instanceArgs (namedSort "C") [attr "cell" []],
    sym "u" [] S [hook "unit"], sym "e" args S [hook "element"], sym "f" [S,S] S [hook "concat"],
    sym "wrong" [S,S] S [attr "hook" [.string "LIST.concat"]]]
  let parent := sym "parent" [S] (namedSort "P") [attr "cell" []]
  return ⟨[], [⟨⟨⟨"M"⟩⟩, sort :: syms ++ (if hasParent then [parent] else []), []⟩]⟩

private def K := namedSort "Key"
private def C := namedSort "C"
private def S := namedSort "Y"
private def mapText := text "MAP" [K,C] [K, namedSort "Other"]
private def setText := text "SET" [C] []
private def key := "kk:t405-hook-attribute"

-- Neither a matching second constructor argument, an absent parent, nor a LIST
-- collection with the same cell declarations satisfies (5).
#guard (collAts (text "MAP" [K,C] [namedSort "Other", K])).isEmpty
#guard (collAts (text "SET" [C] [] false)).isEmpty
#guard (collAts (text "LIST" [C] [])).isEmpty

private def mapSig : CollSignature := ⟨⟨"MAP.Map", S, "u", "e", "f"⟩, some (K,C)⟩
private def setSig : CollSignature := ⟨⟨"SET.Set", S, "u", "e", "f"⟩, some (C,C)⟩
#guard collAts mapText == [mapSig]
#guard collAts setText == [setSig]
#guard domainAxioms mapText ==
  (collMuAx mapSig K C :: collOrderAxs mapSig ++ [mapSharedKeyAx mapSig K C, mapDisjointAx mapSig K C]).map (key, ·)
#guard domainAxioms setText ==
  (collMuAx setSig C C :: collOrderAxs setSig ++ [setDisjointAx setSig C]).map (key, ·)

private def pat (s : String) := (Kore.parsePattern s).toOption.get!
#guard (collMuAx mapSig K C).pattern ==
  pat r#"\mu{}(@X:Y{}, \or{Y{}}(u{}(), \exists{Y{}}(K:Key{}, \exists{Y{}}(V:C{}, f{}(e{}(K:Key{}, V:C{}), @X:Y{})))))"#
#guard collSameItem mapSig "E" 1 "F" 2 K C ==
  pat r#"\and{Y{}}(\equals{Key{},Y{}}(EK1:Key{},FK2:Key{}),\equals{C{},Y{}}(EV1:C{},FV2:C{}))"#
#guard collItemAt setSig "E" 1 C C == pat "e{}(E1:C{})"

end CellCollectionSentences
