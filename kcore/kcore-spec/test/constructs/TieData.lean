/- Refresh the C14 data literals of a tie.
   From kcore-spec: lake env lean --run test/constructs/TieData.lean test/TieE6ModArray.lean
   Compare parsed literals before writing. An unrecognized sentence or a change outside
   the typed conditional migration is a finding, and leaves the file intact. -/
import KcoreSpec.TieHeads
import KcoreSpec.TieParamLemma
import KcoreSpec.RegistryIteArity
import KcoreSpec.LibEvCeil
import Lean.Data.Json.Parser

open KCore Faithful KoreAML
namespace TieData

/-- The supported classes are recognized on the original user axioms, including the sort
arguments of applied symbols. Only a builtin equation on a certified conditional instance
can migrate from no direction to library. -/
def classify (d : Definition) (heads : List (String × List Kore.KSort)) (a : Kore.Axiom) :
    Except String String := do
  let c := d.sem
  if !(appHeadsOf a.pattern).all heads.contains then return "no direction"
  -- A top-level rewrite relates two configurations, with the additional definedness
  -- premise in the corresponding Γ rule. Its C14 direction is weaker.
  if (Parse.scanRewrite (.axiom a)).isSome then return "rewrite rule"
  let has := AttrsAgree.has a.attributes
  if has "subsort" then return "subsort"
  if has "constructor" then
    match Parse.ctorAxiomClass a with
    | some .noJunk => return "no junk"
    | some .injectivity => return "injectivity"
    | some .distinctCtors => return "distinctness"
    | _ => throw "unknown constructor sentence"
  if let some (f, _) := functionalAx? a then
    if c.ctorSigs.any (fun s => c.symName s.name == f) then return "constructor functional"
    if c.allFns.any (fun fn => c.symName fn.label == f) then return "function functional"
    if hookSigs.any (fun s => c.symName s.name == f) then return "hooked functional"
    -- The text declares this uninterpreted parameter total; its functionality is owed by H.
    if isParamFunctional d a then return "parameter functional"
    throw s!"unrecognized functional symbol {f}"
  if Parse.isIdemLaw a then return "set idempotence"
  if Parse.isCollectionLaw a then return "collection law"
  if has "simplification" && a.sortVars == [KoreAML.Rv, LibEv.Q0v] then
    -- The six refuted patterns of LibEvCeil. Other library simplifications also
    -- use set variables (for example the Bool equations).
    let cases := [(intTMod, intNe), (intTDiv, intNe), (intEMod, intNe), (intShl, intGe), (intShr, intGe)]
    if (LibEv.ceilMapEqn :: cases.map (fun (f, g) => LibEv.ceilIntEqn f g)).any
        (fun eq => eq.patR c.registryNames == a.pattern) then return "set-variable lemma"
  if !has "simplification" && c.allFns.any (fun fn => AttrsAgree.eqnHeadIs (c.symName fn.label) a.pattern) then
    return "function equation"
  if Parse.isLibrarySentence (.axiom a) then return "library"
  throw "unrecognized sentence"

open Std.Internal.Parsec Std.Internal.Parsec.String

structure Literal (α : Type) where
  startPos : String.Pos.Raw
  stopPos : String.Pos.Raw
  val : α

def located (base : String.Pos.Raw) (p : Parser α) : Parser (Literal α) := fun it =>
  match p it with
  | .error i e => .error i e
  | .success i v => .success i ⟨it.2.offset.offsetBy base, i.2.offset.offsetBy base, v⟩

def separated (left right : Char) (p : Parser α) : Parser (List α) := do
  skipString (toString left); ws
  if (← peek?) == some right then skip; return []
  let x ← p <* ws
  let xs ← many (skipString "," *> ws *> p <* ws)
  skipString (toString right)
  return x :: xs.toList

def rows (p : Parser α) (base : String.Pos.Raw) : Parser (List (String × Literal α)) := do
  let pairs ← separated '[' ']' do
    skipString "("; ws; skipString "\""
    let key ← Lean.Json.Parser.str
    ws; skipString ","; ws
    let v ← located base p
    ws; skipString ")"
    return (key, v)
  unless pairs.map (·.1) == tieClasses.map (·.1) do fail "unexpected class names or order"
  return pairs

/-- Isolate a literal in the writer's Lean declaration format. Parse the entire value
and retain its byte positions so other rows and the surrounding proofs are preserved. -/
def literal (src name before after : String) (p : String.Pos.Raw → Parser α) : Except String α := do
  let [pre, tail] := src.splitOn ("\n" ++ name ++ " :") | throw s!"expected one {name}"
  let decl := (tail.splitOn "\n\n").head! ++ "\n\n"
  let [lhs, rhs] := decl.splitOn before | throw s!"expected {before.quote} in {name}"
  let [body, _] := rhs.splitOn after | throw s!"expected {after.quote} in {name}"
  let offset := (pre ++ "\n" ++ name ++ " :" ++ lhs ++ before).rawEndPos
  (ws *> p offset <* ws <* eof).run body |>.mapError (fun e => s!"{name}: {e}")

structure Edit where
  startPos : String.Pos.Raw
  stopPos : String.Pos.Raw
  value : String
  report : String

def Literal.edit (lit : Literal α) (value report : String) : Edit :=
  ⟨lit.startPos, lit.stopPos, value, report⟩

def formatIndices (xs : List Nat) : String :=
  "[" ++ String.join (xs.zipIdx.map fun (n, i) =>
    (if i == 0 then "" else if i % 19 == 0 then ",\n      " else ", ") ++ toString n) ++ "]"

def edits (src : String) (k : Kore.Definition) (d : Definition) :
    Except String (List Edit) := do
  let c := d.sem
  let some m := k.modules.getLast? | throw "missing user module"
  let ads := k.axiomDecls.filter (·.module == m.name.ident.name)
  let heads := gammaHeads c
  let typed := c.params.filter fun p => TieCheck.iteArity k c (symArityItem c p.sig)
  let mut account : List (Nat × String) := []
  let mut movable := []
  for ad in ads do
    let cls ← (classify d heads ad.ax).mapError (fun e => s!"sentence {ad.index}: {e}")
    account := (ad.index, cls) :: account
    if cls == "library" && (Parse.rawEqn? ad.ax).any (fun eq => typed.any (fun p => c.symName p.sig.name == eq.fn)) then
      movable := ad.index :: movable
  let classes ← literal src "def classes" " :=\n" "\n\n" (rows (separated '[' ']' digits))
  let sizes ← literal src "theorem account_sizes" " =\n" " := by" (rows digits)
  unless (classes.flatMap (·.2.val)).mergeSort == ads.map (·.index) do
    throw "recorded classes do not partition the user axioms"
  let inTextOrder := account.reverse
  let mut changes := []
  for ((name, indices), (_, count)) in classes.zip sizes do
    let old := indices.val
    let expected := (inTextOrder.filter (·.2 == name)).map (·.1)
    let added := expected.filter (!old.contains ·)
    let removed := old.filter (!expected.contains ·)
    if old != expected then
      unless (name == "library" && removed.isEmpty && !added.isEmpty && added.all movable.contains &&
              expected.filter (!added.contains ·) == old) ||
             (name == "no direction" && added.isEmpty && !removed.isEmpty && removed.all movable.contains &&
              old.filter (!removed.contains ·) == expected) do
        throw s!"unexplained {name} change: added {added}, removed {removed}"
      changes := (indices.edit (formatIndices expected)
        s!"classes[{name}]: added {added}, removed {removed}") :: changes
    let n := count.val
    if n != expected.length then
      unless n == old.length do throw s!"unexplained recorded size for {name}: {n}"
      changes := (count.edit (toString expected.length)
        s!"account_sizes[{name}]: {n} -> {expected.length}") :: changes
  let size ← literal src "theorem sig_sizes" " = " " := by" (located · digits)
  let old := size.val
  let sig := sigItems c
  let n := sig.length
  if old != n then
    -- Account for the delta against the old origin predicate, item by item.
    let declared := (Theory.ofDefinition k).signature.map (·.pat)
    let next := (nextArityItem [] (srtOf c topCellSort)).pat
    let extra := sig.filter fun it => !(declared.contains it.pat || it.pat == next || surplusItem k it)
    unless old + extra.length == n && extra.all (TieCheck.iteArity k c) do
      throw s!"unexplained signature size change: {old} -> {n}, extra items {extra.map (·.label)}"
    changes := size.edit (toString n) s!"sig_sizes: {old} -> {n}" :: changes
  let decls ← literal src "theorem decl_counts" " = " " := by" (fun _ => separated '(' ')' digits)
  let syms := k.symbolDecls
  let plain := syms.filter (·.params.isEmpty)
  let known := (kernelSyms c).map fun s => c.symName s.name
  let held := (plain.filter fun sd => known.contains sd.name).length
  let expected := [k.sortDecls.length, (k.sortDecls.filter (·.params.isEmpty)).length, syms.length,
                   held, syms.length - plain.length, plain.length - held]
  unless decls == expected do throw s!"unexplained declaration counts: {decls} -> {expected}"
  return changes.mergeSort (fun a b => a.startPos.byteIdx >= b.startPos.byteIdx)

end TieData

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "usage: TieData.lean test/TieFIXTURE.lean")
  let src ← IO.FS.readFile file
  let [path] := (src.splitOn "\n").filterMap (fun l => l.dropPrefix? "kore_term kore from ")
    | throw (IO.userError s!"expected one kore_term for {file}")
  let input ← IO.ofExcept ((Lean.Json.parse path.toString).bind Lean.Json.getStr?)
  unless src.contains ("\ndefinition_of defn from " ++ path.toString ++ "\n") do
    throw (IO.userError "definition_of and kore_term must name the same fixture")
  let text ← IO.FS.readFile input
  let .ok k := Kore.parseDefinition text | throw (IO.userError s!"cannot parse {input}")
  let .ok d := KCore.Parse.parse k | throw (IO.userError s!"KCore refused {input}")
  let changes ← IO.ofExcept (TieData.edits src k d)
  unless changes.isEmpty do
    let dst := changes.foldl (fun (s : String) e =>
      String.Pos.Raw.extract s 0 e.startPos ++ e.value ++
        String.Pos.Raw.extract s e.stopPos s.rawEndPos) src
    let tmp := file ++ s!".{← IO.Process.getPID}.tmp"
    IO.FS.withFile tmp .writeNew fun handle => do
      try
        handle.putStr dst
        handle.flush
        if (← IO.FS.readFile file) != src then throw (IO.userError s!"{file} changed while computing the pins")
        IO.FS.rename tmp file
      catch err =>
        IO.FS.removeFile tmp
        throw err
    for e in changes.reverse do IO.println s!"{file} {e.report}"
