import KcoreSpec.Spec
import KcoreSpec.Evaluation
import KcoreSpec.Emit
import Lake.Toml.Load

/-! Interpretations of the registry points at total library symbols. -/

set_option autoImplicit false

namespace KCore.RegistryRest

private def decision (rows : Array Lake.Toml.Value) (name field : String) : IO String := do
  for row in rows do
    let .table _ t := row | throw (IO.userError "invalid registry row")
    if let some (.string _ rowName) := t.find? `name then
      if rowName == name then
        let some (.string _ "decided") := t.find? `status | throw (IO.userError s!"undecided row {name}")
        let some (.string _ pick) := t.find? (Lean.Name.mkSimple field)
          | throw (IO.userError s!"{name} has no {field}")
        return pick
  throw (IO.userError s!"missing registry row {name}")

/- Lake tracks the registry as an input. A changed decision requires updating these
graphs before they can elaborate, including when a rest becomes a named value. The
empty-needle graphs are quantified over one bit, `Reading.occursAtLength`; the three
empty-needle rows decide its `true` instance (search-at-length occurs-at-length, and
count-empty-needle and replace-empty-needle description), so the graphs cover the default and
are weaker than it. -/
open Lean Elab in
run_cmd do
  let path := (System.FilePath.mk (← readThe Command.Context).fileName).parent.getD "." /
    ".." / ".." / "open-points.toml"
  let source ← IO.FS.readFile path
  let .ok table ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext source path.toString)).toBaseIO
    | throwError "invalid registry {path}"
  let some (.array _ rows) := table.find? `parameter | throwError "missing parameter array"
  for (name, field, expected) in [
      ("float-to-int-non-finite", "default", "rest"),
      ("search-at-length", "default", "occurs-at-length"),
      ("count-empty-needle", "default", "description"), ("rfind-direction", "default", "at-or-before"),
      ("replace-empty-needle", "default", "description")] do
    let actual ← decision rows name field
    unless actual == expected do
      throwError "{name}.{field} is {actual}, but these graphs are written for {expected}"

/-- The library parameter is identified by the declaration's hook and hooked sorts, including
declarations with a user-chosen name. A finite Float at this same head is outside this row. -/
def floatToIntPoint (k : Kore.Definition) (c : Semantics) (p : ParamSig) (vs : List GroundTerm) : Bool :=
  p.impl.isNone && !p.raw &&
    match p.sig.args, vs with
    | [s], [v] =>
      let a := srtOf c s
      let b := srtOf c p.sig.result
      c.lib.carrier s == Srt.float && c.lib.carrier p.sig.result == Srt.int &&
        (Spec.hookedSorts k "FLOAT.Float").contains a && (Spec.hookedSorts k "INT.Int").contains b &&
        (Spec.hookedAt k "FLOAT.float2int" [a] b).any (fun d => d.name == c.symName p.sig.name &&
          (KoreAML.Parse.hasAttr d.attrs "total" || KoreAML.Parse.hasAttr d.attrs "functional")) &&
        (asDatum (v.toLib c.lib)).any fun
          | .infinity _ | .notANumber => true
          | _ => false
    | _, _ => false

private def replaceEmptyNeedle (cs replacement : List Char) (atEnd : Bool) : GroundTerm :=
  strV ((cs.flatMap fun ch => replacement ++ [ch]) ++ (if atEnd then replacement else []))

/-- The applications ruled by the shared endpoint choice, including the partial searches
and bounded replacement from which the total STRING results are derived.
At a haystack of length n, the empty needle occurs before each character, and at the end
exactly when the interpretation selects that endpoint. The registry decides the endpoint
(`atEnd = true`): "" occurs at each of the n + 1 indices, so the count is n + 1 and a
replacement puts R before each of the first min(k, n + 1) indices. -/
def emptyNeedleAnswer (atEnd : Bool) (f : Sym) (vs : List GroundTerm) : Option GroundTerm := do
  match f, vs with
  | stringFind, [s, n, i] =>
    let cs ← asStr s
    guard (asStr n == some [] && asInt i == some (cs.length : Int))
    return int (if atEnd then cs.length else -1)
  | stringRfind, [s, n, i] =>
    let cs ← asStr s
    let index ← asInt i
    guard (asStr n == some [] && decide ((cs.length : Int) ≤ index))
    return int (if atEnd then cs.length else (cs.length : Int) - 1)
  | stringCountAll, [s, n] =>
    guard (asStr n == some [])
    let cs ← asStr s
    return int (cs.length + atEnd.toNat : Nat)
  | stringReplaceAll, [s, n, r] =>
    guard (asStr n == some [])
    let cs ← asStr s
    let replacement ← asStr r
    return replaceEmptyNeedle cs replacement atEnd
  | stringReplace, [s, n, r, i] =>
    let cs ← asStr s
    let count ← asInt i
    guard (asStr n == some [] && decide ((cs.length : Int) < count))
    let replacement ← asStr r
    return replaceEmptyNeedle cs replacement atEnd
  | stringReplaceFirst, [s, n, r] =>
    guard (asStr s == some [] && asStr n == some [])
    let replacement ← asStr r
    return strV (if atEnd then replacement else [])
  | _, _ => none

/-- Each non-finite conversion is an integer chosen by the interpretation. All STRING
projections use one bit for the entire interpretation, including across declarations. -/
structure Reading (k : Kore.Definition) (c : Semantics) where
  occursAtLength : Bool
  floatToIntTotal : ∀ (p : ParamSig) vs, c.lookupParam p.sig.name = some p → c.sortsOf vs = some p.sig.args →
    floatToIntPoint k c p vs = true → (c.paramVal p.sig.name vs).isSome = true

variable {k : Kore.Definition} {c : Semantics}

def Reading.fixedAnswer (R : Reading k c) : Sym → List GroundTerm → Option GroundTerm := emptyNeedleAnswer R.occursAtLength

/-- Follow the declaration used by parameter evaluation, with its carrier conversion. -/
def Reading.parameterAnswer (R : Reading k c) (p : ParamSig) (vs : List GroundTerm) : Option GroundTerm := do
  guard (c.lookupParam p.sig.name == some p)
  if let some g := p.impl then
    let sig ← lookupSig hookSigs g
    guard (p.sig.args.map c.lib.carrier == sig.args && c.lib.carrier p.sig.result == sig.result)
    return (← R.fixedAnswer g (c.libArgs g vs)).asSort c.lib p.sig.result
  guard (floatToIntPoint k c p vs)
  c.paramVal p.sig.name vs

end KCore.RegistryRest
