import KcoreSpec.SchemaObligations
import KcoreSpec.ReverseIndex

set_option autoImplicit false

namespace KCore.EmptyMapSizeTest

open ML Faithful TieCheck

private def graph (c : Semantics) (n : Int) : KoreAML.P :=
  KoreAML.den (symApp c mapSize (GroundTerm.koreList c [.map Srt.map []])) ≡ KCore.den c (int n)

-- The expected equation is the fixed-hook obligation for every semantics.
example (c : Semantics) : ΓDomains c (graph c 0) := by
  refine .inl ⟨⟨mapSize, [Srt.map], Srt.int⟩, [.map Srt.map []], some (int 0),
    by decide, ?_, rfl, (fun h => nomatch h), rfl⟩
  exact sortsOf_cons.mpr ⟨_, _, sortOf_libMap.mpr ⟨rfl, rfl⟩, sortsOf_nil, rfl⟩

private def sem : Semantics :=
  { lib := {}, sortNames := [], symNames := [], userSorts := [], ctors := [], fns := []
    userSubsorts := [], pgmSort := Srt.k, rules := [] }

private def text : Option Kore.Definition := (Kore.parseDefinition r#"[]
module M
  sort SortKItem{} []
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortMap{} [hook{}("MAP.Map"), element{}(entry{}())]
  symbol entry{}(SortKItem{},SortKItem{}) : SortMap{} [hook{}("MAP.element")]
  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [hook{}("MAP.unit")]
  hooked-symbol LblsizeMap{}(SortMap{}) : SortInt{} [hook{}("MAP.size")]
  sort Count{} [hook{}("INT.Int")]
  sort Ledger{} [hook{}("MAP.Map"), element{}(binding{}())]
  symbol binding{}(SortKItem{},SortKItem{}) : Ledger{} [hook{}("MAP.element")]
  symbol nilLedger{}() : Ledger{} [hook{}("MAP.unit")]
  symbol countBindings{}(Ledger{}) : Count{} [hook{}("MAP.size")]
  symbol otherUnit{}() : Ledger{} []
  symbol wrongArity{}(Ledger{}) : Ledger{} [hook{}("MAP.unit")]
  symbol otherSize{}(Ledger{}) : Count{} []
  symbol wrongResult{}(Ledger{}) : Ledger{} [hook{}("MAP.size")]
  sort Foreign{} [hook{}("MAP.Map"), element{}(foreignEntry{}())]
  symbol foreignEntry{}(Count{},Count{}) : Foreign{} [hook{}("MAP.element")]
  symbol foreignUnit{}() : Foreign{} [hook{}("MAP.unit")]
  symbol foreignSize{}(Foreign{}) : Count{} [hook{}("MAP.size")]
endmodule []"#).toOption

-- Each size pairs only with the declared nullary unit at its own map sort.
-- Both declaration keywords and renamed symbols and result sorts reach the graph.
#guard text.map (fun k => (Spec.emptyMapSizeItems k).map (·.pat)) == some
  [graph sem 0, KoreAML.den (KoreAML.ap "countBindings" [KoreAML.ap "nilLedger" []]) ≡
    KoreAML.den (.dv (Spec.namedSort "Count") "0")]

-- The finite text theory certifies Γ's graph even without a written equation.
#guard text.map (fun k =>
  let sentences := textSentences [] [] k
  certify1 sentences (graph sem 0) && !certify1 sentences (graph sem 1)) == some true

-- The reverse index attributes each emitted equation to its finite generator.
#guard text.map (fun k =>
  let rows := (Reverse.finiteIndex [] [] k).filter (·.origin.generator == "emptyMapSizeItems")
  rows.map (·.item.pat) == (Spec.emptyMapSizeItems k).map (·.pat)) == some true

end KCore.EmptyMapSizeTest
