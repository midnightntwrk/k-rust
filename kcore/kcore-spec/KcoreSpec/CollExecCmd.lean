/-
  KCore, checked layer: reading a configuration and printing successors for the executable step of
  CollExec.lean (`kcore exec`, KcoreGen.lean, and test/CollExec.lean).

  A configuration is a KORE pattern without variables. It is read with the reader's own
  translation of patterns (`Parse.term`, the definition's names) into a term, and its value is that
  term's value (`CExec.evalT` under the empty substitution: constructors build terms, the
  collection symbols build collections, functions are evaluated), kept when it is a configuration
  (`sortOf` is the top cell's sort). A value is printed back as KORE by `GroundTerm.kore`.
-/
import KcoreSpec.CollExec
import KcoreSpec.Statements

set_option autoImplicit false

namespace KCore.CExec

open KCore

/-- The definition has passed the whole-definition check before any rule or clause is tried. -/
abbrev Ready := { c : Semantics // execReady c = true }

def unsupportedReadiness := "unsupported: readiness"

def readinessExit : UInt32 := 4

def ready? (c : Semantics) : Except String Ready :=
  if h : execReady c = true then .ok ⟨c, h⟩ else .error unsupportedReadiness

/-- The names used to read a printed configuration, including displaced registry names and
the literal carriers of the definition's own sorts. -/
def namesOf (c : Semantics) : Parse.Names :=
  { sorts := c.sortNames, syms := c.symNames, renderedNames := true
    carriers := c.lib.carriers.map fun (s, b) => (c.sortName s, regSortNames.getD b "") }

/-- Read constructor configurations without spending evaluation fuel. At empty
intake the final recursive sort check validates the value in one pass. With
rows, validate an injection's source before embedding can erase its spelling,
and filter each hooked parameter answer at its declared sort. -/
partial def quickValue (c : Semantics) (t : Term) (rows : List CellCollection.Row := []) : Option GroundTerm :=
  match t with
  | .dv s l => some (.dv s l)
  | .inj a b p => do
    let v ← quickValue c p rows
    guard (rows.isEmpty || (c.subsorts.contains (a,b) && CellCollection.valueSort c rows v == some a))
    return CellCollection.inject c rows a b v
  | .app f ts => do
    let vs ← ts.mapM fun p => quickValue c p rows
    if c.isCtor f then some (.ctor f vs)
    else if isHook f then (c.hookRes f vs (CellCollection.valueSort c rows)).join
    else match c.lookupParam f with
      | some k => match k.impl with
        | some g =>
          let v ← (c.hookRes g (c.libArgs g vs)).join
          let w := v.asSort c.lib k.sig.result
          guard (rows.isEmpty || CellCollection.valueSort c rows w == some k.sig.result)
          return w
        | none => none
      | none => none
  | _ => none

/-- The value of a KORE pattern without variables, or why it has none. -/
def valueOfPattern (c : Ready) (p : Kore.Pattern) (rows : List CellCollection.Row := []) : Except String GroundTerm := do
  let (t, vs) ← match Parse.term (namesOf c) [] p with
    | .ok r => pure r
    | .error f => throw s!"not read: {reprStr f.reason} {f.detail}"
  unless vs.isEmpty do throw s!"the pattern has variables ({vs.length})"
  if !rows.isEmpty && (sortOfTerm (c.val.rhsCtx (c.val.fns.map Fn.sig)) [] t).isNone then
    throw "the ground term is ill-sorted"
  if let some v := quickValue c t rows then return v
  match evalT c Exec.fuel [] t rows with
  | some (some v) => pure v
  | some none => throw "the pattern has no value (undefined)"
  | none => throw "the pattern's value is out of fuel"

/-- A configuration read from KORE text. -/
def Ready.configOfText (c : Ready) (text : String) (rows : List CellCollection.Row := []) : Except String GroundTerm := do
  let p ← match Kore.parsePattern text.trimAscii.toString with
    | .ok p => pure p
    | .error e => throw s!"KORE read error {e}"
  let v ← valueOfPattern c p rows
  unless CellCollection.valueSort c.val rows v == some topCellSort do throw "the value is not a configuration (not of the top cell's sort)"
  pure v

def configOfText (c : Semantics) (text : String) : Except String GroundTerm := do
  (← ready? c).configOfText text

/-- A value as KORE text. -/
def showValue (c : Semantics) (v : GroundTerm) : String := Kore.Printer.pattern (v.kore c)

/-- The run from x: at most `bound` steps, each to the first successor; the configurations visited
after x, and whether a step had several successors. -/
def runFrom (c : Ready) (n bound : Nat) (start : GroundTerm) (rows : List CellCollection.Row := []) :
    List GroundTerm × Bool := match bound, start with
  | 0, _ => ([], false)
  | k + 1, x =>
    match successorsN c n x rows with
    | [] => ([], false)
    | y :: ys =>
      let (rest, br) := runFrom c n k y rows
      (y :: rest, br || ys.any (fun z => !Exec.same z y))

/-- Execute a parsed definition for the command, checking readiness before reading the input. -/
def execDefinition (c : Semantics) (cfgFile : String) (steps fuel : Nat)
    (out err : String → IO Unit) : IO UInt32 := do
  let .ok ready := CExec.ready? c | err CExec.unsupportedReadiness; return CExec.readinessExit
  out "readiness (CExec.execReady): holds"
  let x ← match ready.configOfText (← IO.FS.readFile cfgFile) with
    | .ok x => pure x
    | .error e => err s!"{cfgFile}: {e}"; return 1
  if steps ≤ 1 then
    let ys := (CExec.successorsN c fuel x).foldl
      (fun acc y => if acc.any (Exec.same · y) then acc else acc ++ [y]) []
    out s!"successors: {ys.length}"
    for y in ys do out (CExec.showValue c y)
    if CExec.outOfFuel c fuel x then out "out of fuel: a rule's requires or right-hand side was not evaluated"
  else
    let (path, branched) := CExec.runFrom ready fuel steps x
    let last := path.getLast?.getD x
    let stuck := (CExec.successorsN c fuel last).isEmpty
    out s!"steps: {path.length}{if stuck then " (no successor)" else " (bound reached)"}{if branched then ", a step had several successors (the first taken)" else ""}"
    out (CExec.showValue c last)
    if stuck && CExec.outOfFuel c fuel last then out "out of fuel: a rule's requires or right-hand side was not evaluated"
  return 0

end KCore.CExec
