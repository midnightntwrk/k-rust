import KcoreSpec.SchemaObligations

set_option autoImplicit false

namespace KCore.SchemaObligationsTest

open TieCheck

private def text (body : String) : Option Kore.Definition :=
  (Kore.parseDefinition ("[]\nmodule M\n" ++ body ++ "\nendmodule []")).toOption

private def intDecl := "hooked-sort SortInt{} [hook{}(\"INT.Int\")]\n"
private def powerDecl := "hooked-symbol Lbl'UndsXor-'Int'Unds'{}(SortInt{},SortInt{}) : SortInt{} [hook{}(\"INT.pow\")]\n"
private def observed (l : String) :=
  let dv := "\\dv{SortInt{}}(\"" ++ l ++ "\")"
  "axiom{R} \\equals{SortInt{},R}(" ++ dv ++ "," ++ dv ++ ") []\n"

private def sem : Semantics :=
  { lib := {}, sortNames := [], symNames := [], userSorts := [], ctors := [], fns := []
    userSubsorts := [], pgmSort := Srt.k, rules := [] }

private def square (k : Kore.Definition) (result : Int) :=
  literalGraphCheck [] [] k sem intPow [(Srt.int, .int 2), (Srt.int, .int 2)] Srt.int (.int result)

-- The original countermodel's text retains power and Int and writes no literal.
#guard (text (intDecl ++ powerDecl ++ "hooked-symbol p{}() : SortInt{} [hook{}(\"USER.p\")]\n" ++
  "symbol f{}() : SortInt{} [function{}()]")).map (fun k =>
    !silentHooksDetached k && !writtenLiteral k "4" &&
    !literalOneCheck [] [] k "Int" "4" && !literalApartCheck [] [] k "Int" "4" "5" && !square k 4) == some true

-- The arities are collected from the written literals. The singleton, apartness and power equation
-- are supplied by the hook convention. Two spellings of four denote the same integer.
#guard (text (intDecl ++ powerDecl ++ observed "2" ++ observed "4" ++ observed "5")).map (fun k =>
  literalOneCheck [] [] k "Int" "4" && literalApartCheck [] [] k "Int" "4" "6" &&
  !literalApartCheck [] [] k "Int" "4" "04" && square k 4 && !square k 5) == some true

#guard (text (intDecl ++ powerDecl ++ observed "2")).map (fun k => !square k 4) == some true
#guard (text "sort F{T} []").map silentHooksDetached == some true

example (k : Kore.Definition) (c : Semantics) : SchemaDvArity [] [] [] k c := schemaDvArity

private def unary : Clause :=
  { vars := [Srt.int], pats := [.var 0], req := none, pre := .top, rhs := .var 0, ens := none }
private def covered (args : List Srt) (clauses : List Clause) :=
  functionsCovered { sem with fns := [{ label := nRegSyms, args, result := Srt.int, clauses }] }

#guard covered [Srt.int] [unary]
#guard covered [] [{ unary with vars := [], pats := [] }]
#guard !covered [Srt.bool] [unary]
#guard !covered [Srt.int] [{ unary with req := some (.dv Srt.bool (.bool false)) }]
#guard !covered [] []

end KCore.SchemaObligationsTest
