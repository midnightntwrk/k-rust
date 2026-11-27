import KcoreSpec.CellModel
import KcoreSpec.CanonValue
import KcoreSpec.CellCollectionTheory
import KcoreSpec.CellCollectionCert

namespace CanonValueTest
open KCore KCore.CellCollection

private def K := nRegSorts
private def C := nRegSorts + 1
private def Y := nRegSorts + 2
private def D := nRegSorts + 3
private def I := Srt.kitem
private def cell : CtorSig := ⟨nRegSyms, [K], C⟩
private def k₀ := GroundTerm.ctor (nRegSyms + 1) []
private def k₁ := GroundTerm.ctor (nRegSyms + 2) []
private def x := GroundTerm.ctor cell.name [k₀]
private def x₁ := GroundTerm.ctor cell.name [k₁]

private def fixture (map : Bool) : Semantics :=
  { lib := {}, sortNames := ["Key","Cell","Collection","Above"],
    symNames := ["cell","k0","k1","unit","entry","concat"],
    userSorts := [K,C,Y,D], ctors := [cell,⟨nRegSyms+1,[],K⟩,⟨nRegSyms+2,[],K⟩],
    userSubsorts := [(C,Y),(Y,D)], fns := [], pgmSort := C, rules := [],
    colls := [⟨Y, if map then .map else .set, if map then K else C,
                if map then some C else none, nRegSyms+3,nRegSyms+4,nRegSyms+5⟩] }

private def row (map : Bool) : Row := ⟨C,Y,nRegSyms+4,if map then some K else none⟩
private def m := fixture true
private def s := fixture false
private def ms := [row true]
private def ss := [row false]

private def written (map : Bool) : Kore.Definition := Id.run do
  let A : Kore.SortVar := ⟨⟨⟨"A"⟩⟩⟩
  let B : Kore.SortVar := ⟨⟨⟨"B"⟩⟩⟩
  let inj : Kore.Sentence := .symbol {
    symbol := { ident := ⟨⟨"inj"⟩⟩, sortVars := [A,B] }
    sorts := [.var A], sort := .var B, attributes := [KoreAML.attr "sortInjection"] }
  let decl : Kore.Sentence := .hookedSort ⟨⟨⟨"SortCollection"⟩⟩, [],
    [KoreAML.attrStr "hook" (if map then "MAP.Map" else "SET.Set"),
     ⟨⟨⟨"element"⟩⟩, [], [KoreAML.ap "entry" []]⟩]⟩
  let attr := [KoreAML.attr "cell"]
  return ⟨[], [⟨⟨⟨"M"⟩⟩, [decl, inj, KoreAML.symbolDecl "cell" ["Key"] "Cell" attr,
    KoreAML.symbolDecl "parent" ["Collection"] "Top" attr,
    KoreAML.symbolDecl "entry" (if map then ["Key","Cell"] else ["Cell"]) "Collection" [],
    KoreAML.subsortAx "Cell" "Collection", KoreAML.subsortAx "Collection" "KItem"], []⟩]⟩

-- The declarations and generator checks admit actual rows of both kinds.
#guard admit (written true) m ms
#guard admit (written false) s ss
#guard !admit (written false) m ms
#guard !admit (written true) m (ms ++ ms)
#guard !admit (written true) { m with userSubsorts := (K,C) :: m.userSubsorts } ms

private def literalSet := { s with lib := { tokenSorts := [Y] } }
private def token := GroundTerm.dv Y (.tok "unrepresented")
example : sortOf literalSet ss token = some Y ∧ project literalSet ss C Y token = none ∧
    admit (written false) literalSet ss = false := by decide +kernel

-- Compare the emitted sentences to the two written-row schemas.
#guard (Spec.convReadingAxioms (written false) .oneCellCollection) ==
  [(0, Spec.cellSetAx "inj" "entry" (srtOf s C) (srtOf s Y))]
#guard (Spec.convReadingAxioms (written true) .oneCellCollection) ==
  [(0, Spec.cellMapAx "inj" "entry" "cell" (srtOf m C) (srtOf m Y) (srtOf m K) [])]
#guard [true,false].all fun map => (Spec.convReadingAxioms (written map) .cellCollectionApart) ==
  [(0, Spec.injApartAx "inj" (srtOf (fixture map) C) (srtOf (fixture map) Y) Spec.kItemSort)]

#guard [true,false].all fun map =>
  let k := written map
  let a := srtOf s C
  let b := srtOf s Y
  let i := Spec.kItemSort
  (Spec.writtenSubsort? k "inj" a b).isSome &&
    [Spec.injectiveAx "inj" a b, Spec.injectiveAx "inj" a i, Spec.injectiveAx "inj" b i,
     Spec.triangleAx "inj" a b i].all (Spec.injAxioms k).contains

private def mx := GroundTerm.map Y [(k₀,x)]
private def sx := GroundTerm.set Y [x]

example : embed? m ms C Y x = some mx ∧ embed? s ss C Y x = some sx ∧
    project m ms C Y mx = some x ∧ project s ss C Y sx = some x ∧
    project m ms Y I (.inj C I x) = some mx ∧ project s ss Y I (.inj C I x) = some sx := by
  decide +kernel

example : sortOf m ms (.inj C Y x) = none ∧ sortOf m ms (.inj Y D mx) = none ∧
    sortOf s ss (.inj C Y x) = none ∧ sortOf s ss (.inj Y I sx) = none ∧
    embed m ms D I (embed m ms Y D mx) = .inj C I x ∧
    project s ss Y D (.inj C D x) = some sx := by decide +kernel

private def outside (c : Semantics) (es : List Row) (v : GroundTerm) : Prop :=
  sortOf c es v = some Y ∧ project c es C Y v = none ∧
    embed? c es Y I v = some (.inj Y I v) ∧ project c es Y I (.inj Y I v) = some v

example : outside s ss (.set Y []) ∧ outside s ss (.set Y [x,x₁]) ∧
    outside m ms (.map Y [(k₁,x)]) ∧ outside m ms (.map Y [(k₀,x),(k₁,x₁)]) := by
  unfold outside
  decide +kernel

-- A subsort of the Set instance can reach the collection through the cell.
-- At the instance sort it has an ordinary tag. Its origin above the Set is K.
private def lower := { s with userSubsorts := (K,C) :: s.userSubsorts }
private def tagged := GroundTerm.inj K C k₀
private def singleton := GroundTerm.set Y [tagged]
#guard admit (written false) lower ss
example : embed? lower ss K Y k₀ = some singleton ∧ embed lower ss Y I singleton = .inj K I k₀ ∧
    project lower ss C Y singleton = some tagged ∧ project lower ss Y I (.inj K I k₀) = some singleton := by
  decide +kernel

-- The curried application in the witnessed model follows the same graph.
private def modelInj (c : Semantics) (es : List Row) (a b : Srt) (v w : GroundTerm) : Prop :=
  (Faithful.Model.Witnessed.stdI_T c es (fun _ _ => False)).evalApp
    (.app .inj [.srt a,.srt b]) (.val v) (.val w)

example : modelInj m ms C Y x mx ∧ modelInj s ss C Y x sx ∧
    modelInj m ms Y I mx (.inj C I x) := ⟨rfl,rfl,rfl⟩

-- Typed certificates read the t244 function bounds on the unit and Map entry.
-- With the unit's bound absent only element-not-unit still passes.
private def boundedText (map unitBound : Bool) : Kore.Definition :=
  let dom := if map then "MAP" else "SET"
  let attrs (op : String) (bound : Bool) :=
    [KoreAML.attrStr "hook" (dom ++ "." ++ op)] ++ (if bound then [KoreAML.attr "function"] else [])
  let sorts := ["SortCell","SortKey"].map fun n => Kore.Sentence.sort ⟨⟨⟨n⟩⟩, [], []⟩
  let decls := [KoreAML.symbolDecl "unit" [] "Collection" (attrs "unit" unitBound),
    KoreAML.symbolDecl "entry" (if map then ["Key","Cell"] else ["Cell"]) "Collection" (attrs "element" true),
    KoreAML.symbolDecl "concat" ["Collection","Collection"] "Collection" (attrs "concat" true)]
  let k := written map
  { k with modules := k.modules.map fun m => { m with sentences := sorts ++ (m.sentences.filter fun
    | .symbol d => d.symbol.ident.ident.name != "entry"
    | _ => true) ++ decls } }

private def certified (map unitBound : Bool) : List Bool :=
  let c := fixture map
  c.colls.flatMap fun s =>
    let pats := if map then [Faithful.mapElemNotUnitAx c s, Faithful.mapUnitSplitAx c s,
      Faithful.mapElemAtomAx c s, Faithful.mapDecompAx c s]
      else [Faithful.setElemNotUnitAx c s, Faithful.setUnitSplitAx c s,
        Faithful.setElemAtomAx c s, Faithful.setDecompAx c s]
    pats.map fun p => CellCollectionCert.cellCert [] [] (boundedText map unitBound) ⟨"", "Coll-Axiom", [], p⟩

#guard certified true true == [true,true,true,true]
#guard certified false true == [true,true,false,false]
#guard certified true false == [true,false,false,false]

private def hookCertified (map unitBound : Bool) : List Bool :=
  let c := fixture map
  c.colls.flatMap fun s =>
    [Faithful.setElemAtomAx c s, Faithful.setDecompAx c s].map fun p =>
      CellCollectionCert.hookCellCert [] [] (boundedText map unitBound) ⟨"", "Coll-Axiom", [], p⟩

#guard hookCertified false true == [true,true]
#guard hookCertified false false == [false,false]
#guard hookCertified true true == [false,false]

end CanonValueTest
