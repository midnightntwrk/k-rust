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
    literalOneCheck [] [] k "Int" "4" && literalApartCheck [] [] k "Int" "4" "5" && square k 4) == some true

-- The hook convention supplies the singleton, apartness and power equation.
-- Two spellings of four denote the same integer.
#guard (text (intDecl ++ powerDecl ++ observed "2" ++ observed "4" ++ observed "5")).map (fun k =>
  literalOneCheck [] [] k "Int" "4" && literalApartCheck [] [] k "Int" "4" "6" &&
  !literalApartCheck [] [] k "Int" "4" "04" && square k 4 && !square k 5) == some true

#guard (text (intDecl ++ powerDecl ++ observed "2")).map (fun k => square k 4) == some true
#guard (text (intDecl ++ powerDecl)).map (fun k => domainHeadsCovered [] [] k sem) == some true
#guard (text (intDecl ++ "symbol Lbl'UndsXor-'Int'Unds'{}(SortInt{},SortInt{}) : SortInt{} []")).map
  (fun k => !domainHeadsCovered [] [] k sem) == some true

-- The Bytes text passes the head check and owns the value item at the empty byte string.
#guard (text "hooked-sort SortBytes{} [hook{}(\"BYTES.Bytes\")]").map (fun k =>
  domainHeadsCovered [] [] k sem && !literalOneCheck [] [] k "Bytes" "" &&
  !literalApartCheck [] [] k "Bytes" "" "a" &&
  sem.sortOf (.dv Srt.bytes (.tok "")) == some Srt.bytes &&
  own k sem (KoreAML.sExists ⟨1⟩ (KCore.sortP "Bytes")
    (ML.equal (KCore.den sem (.dv Srt.bytes (.tok ""))) (.evar ⟨1⟩)))) == some true
#guard (text "sort F{T} []").map silentHooksDetached == some true

example (k : Kore.Definition) (c : Semantics) : SchemaDvArity [] [] [] k c := schemaDvArity

-- These scalar entries of the executor table have no registered attribute to supply their graph.
#guard (hookSigs.filter (fun sig => (sig.result :: sig.args).all Spec.litSorts.contains &&
    !regHookNames.any (fun (f, _) => f == sig.name))).map (·.name) ==
  [freshInt, floatSqrt, floatNe, floatIsInfinite, string2Bool, bool2String]

private def unary : Clause :=
  { vars := [Srt.int], pats := [.var 0], req := none, pre := .top, rhs := .var 0, ens := none }
private def covered (args : List Srt) (clauses : List Clause) :=
  functionsCovered { sem with fns := [{ label := nRegSyms, args, result := Srt.int, clauses }] }

#guard covered [Srt.int] [unary]
#guard covered [] [{ unary with vars := [], pats := [] }]
#guard !covered [Srt.bool] [unary]
#guard !covered [Srt.int] [{ unary with req := some (.dv Srt.bool (.bool false)) }]
#guard !covered [] []

private def convert : ParamSig := ⟨⟨nRegSyms, [Srt.float], Srt.int⟩, none, false, false, false⟩
private def convertSem := { sem with symNames := ["convert"], params := [convert] }
private def conversionText (attrs : String) :=
  text (intDecl ++ "hooked-sort SortFloat{} [hook{}(\"FLOAT.Float\")]\n" ++
    "hooked-symbol convert{}(SortFloat{}) : SortInt{} [" ++ attrs ++ "]")
private def f32 (bits : Nat) := GroundTerm.dv Srt.float (.float 24 8 bits)

-- Selection follows the actual hook and its signature even at another name. Both zero
-- signs and finite operands remain outside it, as does a declaration lacking totality.
#guard (conversionText "functional{}(),hook{}(\"FLOAT.float2int\")").any fun k =>
  let nonfinite := [0x7f800000, 0xff800000, 0x7fc00000]
  let finite := [0, 0x80000000, 0x3f800000]
  let atPoint := fun bits => RegistryRest.floatToIntPoint k convertSem convert [f32 bits]
  nonfinite.all atPoint && !finite.any atPoint
#guard (conversionText "hook{}(\"FLOAT.float2int\")").any fun k =>
  !RegistryRest.floatToIntPoint k convertSem convert [f32 0x7fc00000]
#guard (conversionText "functional{}(),hook{}(\"OTHER.convert\")").any fun k =>
  !RegistryRest.floatToIntPoint k convertSem convert [f32 0x7fc00000]

private def convertAt (n : Int) := convertSem.withHooks ⟨fun _ _ => some (int n)⟩
private def convertReading (k : Kore.Definition) (n : Int) : RegistryRest.Reading k (convertAt n) :=
  RegistryRest.Reading.ofParamsTotal false (tp := [convert.sig.name]) (by
    intro p hp _ _ vs _
    obtain rfl : p = convert := List.mem_singleton.mp hp
    exact ⟨int n, rfl, rfl⟩) (by
    intro p vs lookup _
    obtain rfl : p = convert := List.mem_singleton.mp (Faithful.lookupParam_mem lookup)
    exact List.mem_singleton_self _)

#guard (conversionText "total{}(),hook{}(\"FLOAT.float2int\")").any fun k =>
  [(-3 : Int), 47].all fun n =>
    let R := convertReading k n
    (R.parameterAnswer convert [f32 0x7fc00000]).any fun v => GroundTerm.cmp v (int n) == .eq

private def countAlias : ParamSig where
  sig := ⟨nRegSyms, [nRegSorts, nRegSorts], nRegSorts + 1⟩
  impl := some stringCountAll
private def aliasSem := { sem with
  params := [countAlias]
  lib := { carriers := [(nRegSorts, Srt.string), (nRegSorts + 1, Srt.int)] } }
private def aliasReading (k : Kore.Definition) (b : Bool) : RegistryRest.Reading k aliasSem where
  occursAtLength := b
  floatToIntTotal p vs lookup _ point := by
    have hp := Faithful.lookupParam_mem lookup
    change p ∈ [countAlias] at hp
    simp only [List.mem_singleton] at hp
    subst p
    simp [RegistryRest.floatToIntPoint, countAlias] at point

#guard (text "").any fun k =>
  [false, true].all fun b =>
    let R := aliasReading k b
    let args := [GroundTerm.dv nRegSorts (.tok "ab"), .dv nRegSorts (.tok "")]
    (R.parameterAnswer countAlias args).any fun v =>
      GroundTerm.cmp v (.dv (nRegSorts + 1) (.int (2 + b.toNat : Nat))) == .eq

-- At each admitted interpretation the right side is that interpretation's parameter
-- value. Changing its integer at this point changes the selected equation.
example (H : HookParams) (k : Kore.Definition) (R : RegistryRest.Reading k (convertSem.withHooks H))
    (point : RegistryRest.floatToIntPoint k (convertSem.withHooks H) convert [f32 0x7fc00000] = true) :
    ∃ v, (convertSem.withHooks H).paramVal convert.sig.name [f32 0x7fc00000] = some v ∧
      (convertSem.withHooks H).sortOf v = some Srt.int ∧
      let φ := restGraphEquation (convertSem.withHooks H) convert.sig.name [f32 0x7fc00000] (some v)
      (∀ σ ∈ psyms φ, ¬ detNames k (convertSem.withHooks H) σ) →
        quantifiedRestGraphs k (convertSem.withHooks H) R φ :=
  floatToInt_rest_graph R (p := convert) (vs := [f32 0x7fc00000]) (by rfl) (by rfl) point

end KCore.SchemaObligationsTest
