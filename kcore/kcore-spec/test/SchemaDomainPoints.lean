import KcoreSpec.FaithOK
import KcoreSpec.Parse
import KcoreSpec.RegistryRest
import Lake.Toml.Load

/-! Audit of reading-dependent hook graphs and the adjacent silent points.
A witness records the result of the fixed hook before any interpretation supplies a fallback.
The registry lookup also covers catalogue points that currently have no parameter. -/

namespace SchemaDomainPoints

open KCore
open KCore.Faithful

private inductive Answer where
  | value (v : GroundTerm)
  | nan (v : GroundTerm)
  | bottom
  | fallback

private structure Point where
  symbol : Sym
  args : List GroundTerm
  answer : Answer
  entry : String
  parameter : Option String

private def bytes (s : String) := bytesV s.toList
private def str (s : String) := strV s.toList
private def f32 (bits : Nat) : GroundTerm := .dv Srt.float (.float 24 8 bits)

/-- Representative sorted calls at which readings differ. Multiple operations may share a row
of the registry, and one operation may have several independently ruled points. -/
private def points : List Point :=
  [⟨bytes2Int, [bytes "", .ctor bigEndianBytes [], .ctor signedBytes []], .value (int 0),
      "kk:t445-bytes2int-empty", some "bytes-to-int-empty"⟩,
   ⟨bytesReplaceAt, [bytes "ab", int 1, bytes "x"], .value (bytes "ax"),
      "kk:t178-replaceat-end-bound", some "replaceat-end-bound"⟩,
   ⟨bytesReplaceAt, [bytes "abc", int (-1), bytes "xy"], .bottom,
      "kk:t447-replaceat-memset-negative-start", some "bytes-negative-start"⟩,
   ⟨bytesMemset, [bytes "abc", int (-1), int 2, int 0], .bottom,
      "kk:t447-replaceat-memset-negative-start", some "bytes-negative-start"⟩,
   ⟨bytesReplaceAt, [bytes "a", int 2, bytes ""], .fallback,
      "kk:t448-replaceat-empty-off-range", some "replaceat-empty-off-range"⟩,
   ⟨bytesMemset, [bytes "ab", int 0, int 1, int 200], .fallback,
      "kk:t450-memset-value-range", some "memset-value-range"⟩,
   ⟨bytesMemset, [bytes "a", int 0, int 2, int 0], .fallback,
      "kk:t179-memset-bounds", some "memset-bounds"⟩,
   ⟨bytesPadLeft, [bytes "a", int 2, int 120], .value (bytes "xa"),
      "kk:t181-pad-at-least", some "bytes-pad-added-length"⟩,
   ⟨bytesPadRight, [bytes "a", int 2, int 120], .value (bytes "ax"),
      "kk:t181-pad-at-least", some "bytes-pad-added-length"⟩,
   ⟨base2String, [int 255, int 16], .value (str "ff"),
      "kk:t466-string-int-conversions-off-syntax", some "base2string-letter-case"⟩,
   ⟨string2Base, [str "-10", int 2], .value (int (-2)),
      "kk:t173-string2base-sign", none⟩,
   ⟨string2Base, [str "5", int 37], .bottom,
      "kk:t173-string2base-sign", none⟩,
   ⟨floatLt, [f32 0xff800000, f32 0x7f800000], .value (bool true), "kk:t144-float-comparisons", some "float-infinity-token-order"⟩,
   ⟨floatIsInfinite, [f32 0x7f800000], .value (bool true), "kk:t147-float-defined-ops", some "float-isinfinite-at-infinity-tokens"⟩,
   ⟨floatNeg, [f32 0x7f800000], .value (f32 0xff800000), "kk:t143-float-special-operands", some "float-neg-infinity"⟩,
   ⟨floatAbs, [f32 0xff800000], .value (f32 0x7f800000), "kk:t143-float-special-operands", some "float-abs-infinity"⟩,
   ⟨floatSub, [f32 0, f32 0], .value (f32 0), "kk:t143-float-special-operands", some "float-zero-result-sign"⟩,
   ⟨floatNeg, [f32 0x80000000], .value (f32 0), "kk:t143-float-special-operands", some "float-neg-zero"⟩,
   ⟨intPow, [int 1, int (-3)], .value (int 1), "kk:t202-int-pow-negative", some "int-pow-negative"⟩,
   ⟨intPow, [int 2, int (-3)], .fallback, "kk:t202-int-pow-negative", some "int-pow-negative"⟩,
   ⟨intPowMod, [int 1, int (-3), int 5], .value (int 1), "kk:t208-int-powmod-negative", some "int-powmod-negative"⟩,
   ⟨intPowMod, [int (-1), int (-18446744073709551617), int (-5)], .value (int (-1)),
      "kk:t208-int-powmod-negative", some "int-powmod-negative"⟩,
   ⟨intPowMod, [int 2, int (-3), int 5], .fallback, "kk:t208-int-powmod-negative", some "int-powmod-negative"⟩,
   -- kk:t174-chr-off-range is settled (no value), so it has no row. silentTable still marks both
   -- points silent, which is weaker than the text: Γ states ⊥ only under the parsed default.
   ⟨stringOrd, [str "ab"], .fallback, "kk:t174-chr-off-range", none⟩,
   ⟨stringChr, [int (-1)], .fallback, "kk:t174-chr-off-range", none⟩,
   ⟨stringReplace, [str "a", str "a", str "b", int (-1)], .fallback,
      "kk:t175-replace-negative-count", some "replace-negative-count"⟩,
   ⟨listGet, [.list Srt.list [], int 0], .fallback, "kk:t356-list-off-range", some "list-off-range"⟩,
   ⟨rmLookup, [.map Srt.rangeMap [], kint 0], .fallback, "kk:t355-rangemap-off-domain", some "rangemap-off-domain"⟩,
   ⟨int2Float, [int 1, int 0, int 11], .fallback,
      "kk:t442-float-nonpositive-format-field", some "float-format-nonpositive-field"⟩]

/-- The measured kk:t143-float-special-operands calls on the data of one format.
The sign bit also distinguishes the two zeros when Float comparison equates them. -/
private def specialOperands (p e one inf nan : Nat) : List Point := Id.run do
  let f (bits : Nat) := GroundTerm.dv Srt.float (.float p e bits)
  let sign := 2 ^ (p + e - 1)
  let point (row : String) (op : Sym) (args : List Nat) (out : Nat) : Point :=
    ⟨op, args.map f, if out = nan then .nan (f out) else .value (f out),
      "kk:t143-float-special-operands", some row⟩
  let div := point "float-zero-divisor" floatDiv
  let add := point "float-zero-result-sign" floatAdd
  let sub := point "float-zero-result-sign" floatSub
  let floor := point "float-floor-infinity" floatFloor
  return [
    point "float-abs-nan" floatAbs [nan] nan, point "float-neg-nan" floatNeg [nan] nan,
    point "float-abs-infinity" floatAbs [inf] inf, point "float-abs-infinity" floatAbs [sign + inf] inf,
    point "float-neg-infinity" floatNeg [inf] (sign + inf), point "float-neg-infinity" floatNeg [sign + inf] inf,
    div [one, 0] inf, div [sign + one, 0] (sign + inf), div [one, sign] (sign + inf), div [sign + one, sign] inf,
    div [inf, 0] inf, div [sign + inf, 0] (sign + inf), div [inf, sign] (sign + inf), div [sign + inf, sign] inf,
    div [0, 0] nan, div [0, sign] nan, div [sign, 0] nan, div [sign, sign] nan,
    div [nan, 0] nan, div [nan, sign] nan, floor [inf] inf, floor [sign + inf] (sign + inf),
    add [one, sign + one] 0, add [sign + one, one] 0, sub [one, one] 0, sub [sign + one, sign + one] 0,
    add [0, 0] 0, add [0, sign] 0, add [sign, 0] 0, add [sign, sign] sign,
    sub [0, 0] 0, sub [0, sign] 0, sub [sign, 0] sign, sub [sign, sign] 0]

private def measured : List Point :=
  specialOperands 53 11 0x3ff0000000000000 0x7ff0000000000000 0x7ff8000000000000 ++
  specialOperands 24 8 0x3f800000 0x7f800000 0x7fc00000 ++
  specialOperands 1 3 3 7 16 ++ specialOperands 3 1 2 4 16

private def agrees (p : Point) : Bool :=
  match hook p.symbol p.args, p.answer with
  | some (some v), .value expected => GroundTerm.cmp v expected == .eq
  | some (some v), .nan expected =>
    GroundTerm.cmp v expected == .eq && ((hook floatIsNaN [v]).join.any fun b => GroundTerm.cmp b (bool true) == .eq)
  | some none, .bottom => !silent p.symbol p.args
  | some none, .fallback => silent p.symbol p.args
  | _, _ => false

#guard points.all agrees
#guard measured.all agrees

-- One interpretation fixes the three total results together with their search and
-- bounded-replacement projections. The haystack length is two code points.
private def endpointAnswers (atEnd : Bool) : List (Option GroundTerm) := Id.run do
  let answer := RegistryRest.emptyNeedleAnswer atEnd
  return [answer stringFind [str "ab", str "", int 2],
   answer stringRfind [str "ab", str "", int 5],
   answer stringCountAll [str "ab", str ""],
   answer stringReplace [str "ab", str "", str "x", int 3],
   answer stringReplaceAll [str "ab", str "", str "x"],
   answer stringReplaceFirst [str "", str "", str "x"]]

private def endpointAgrees (atEnd : Bool) (expected : List GroundTerm) : Bool :=
  ((endpointAnswers atEnd).mapM id).any fun actual => GroundTerm.cmpList actual expected == .eq

#guard endpointAgrees false [int (-1), int 1, int 2, str "xaxb", str "xaxb", str ""]
#guard endpointAgrees true [int 2, int 2, int 3, str "xaxbx", str "xaxbx", str "x"]
#guard [false, true].all fun b =>
  let answer := RegistryRest.emptyNeedleAnswer b
  (answer stringFind [str "ab", str "", int 1]).isNone &&
    (answer stringRfind [str "ab", str "", int (-1)]).isNone &&
    (answer stringReplace [str "ab", str "", str "x", int 2]).isNone &&
    (answer stringCountAll [str "ab", str "a"]).isNone &&
    (answer stringReplaceFirst [str "ab", str "", str "x"]).isNone &&
    (answer floatAbs [f32 0xff800000]).isNone &&
    (answer floatAbs [f32 0x7fc00000]).isNone


/-- Points supplied by literal interpretation, declaration reach or library parameters. -/
private structure OtherPoint where
  symbol : String
  point : String
  entry : String
  parameter : Option String

private def otherPoints : List OtherPoint :=
  [⟨"domain literal", "hookless token sort", "kk:t440-hookless-token-dv", some "hookless-token-literal"⟩,
   ⟨"Float literal", "negative zero", "kk:t290-float-literal-neg-zero", some "float-zero-literal-sign"⟩,
   ⟨"Float literal", "exponent without decimal point", "kk:t90-float-literal-forms", some "float-literal-forms"⟩,
   ⟨"MINT.literal", "out of range", "kk:t427-mint-literal-width", some "mint-literal-out-of-range"⟩,
   ⟨"MINT.srem / MINT.urem / MINT.sdiv / MINT.udiv", "zero divisor",
     "kk:t441-mint-division-by-zero", some "mint-division-by-zero"⟩,
   ⟨"Int2BytesNoLen", "unsigned negative", "kk:t444-int2bytes-nolen-unsigned-negative",
     some "int-to-bytes-unsigned-negative"⟩,
   ⟨"MAP.choice / SET.choice", "empty collection", "kk:t206-collection-order-choice",
     some "collection-order-and-choice"⟩,
   ⟨"choice / Set2List / keys_list / values", "multiple members", "kk:t451-collection-member-order",
     some "collection-member-order"⟩,
   ⟨"hooked symbol", "outside the stated library signature", "kk:t207-hook-result-sort",
     some "hook-at-declared-sort"⟩]

#guard ["MINT.srem", "MINT.urem", "MINT.sdiv", "MINT.udiv"].all (fun h => (regHookOf h).isNone)
#guard (Parse.floatLit? "1e3").isSome && (Parse.floatLit? "+.5").isSome
#guard (Parse.floatLit? "-0.0f").any fun lit => GroundTerm.cmp (.dv Srt.float lit) (f32 0x80000000) == .eq

example (c : Semantics) : Srt.kconfigVar ∈ distinctSorts c ∧ ∀ s ∈ c.lib.tokenSorts, s ∈ distinctSorts c := by
  constructor
  · simp only [distinctSorts, List.mem_append, List.mem_cons, true_or, or_true]
  · intro s hs
    simp only [distinctSorts, List.mem_append, hs, or_true, true_or]

private def checkRegistry : IO Unit := do
  let path := "../open-points.toml"
  let input ← IO.FS.readFile path
  let .ok table ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext input path)).toBaseIO
    | throw (IO.userError s!"could not parse {path}")
  let some (.array _ rows) := table.find? `parameter | throw (IO.userError "missing parameter array")
  let bindings ← rows.toList.mapM fun row => do
    let .table _ t := row | throw (IO.userError "expected parameter table")
    let some (.string _ entry) := t.find? `entry | throw (IO.userError "missing entry")
    let some (.string _ name) := t.find? `name | throw (IO.userError s!"missing name for {entry}")
    return (entry, name)
  -- An entry of several points has one registry row per point (kk:t143-float-special-operands's
  -- nine): a point names the row of its own point, which must be among the entry's rows; a point
  -- naming none requires the entry to have no row.
  let entries := otherPoints.map (fun p => (p.entry, p.parameter)) ++ (points ++ measured).map (fun p => (p.entry, p.parameter))
  for (entry, name) in entries.eraseDups do
    let actual := (bindings.filter (·.1 == entry)).map Prod.snd
    match name with
    | some n =>
      unless actual.contains n do
        throw (IO.userError s!"{entry}: expected a row {n}, found {actual}")
    | none =>
      unless actual.isEmpty do
        throw (IO.userError s!"{entry}: expected no row, found {actual}")

#eval checkRegistry

end SchemaDomainPoints
