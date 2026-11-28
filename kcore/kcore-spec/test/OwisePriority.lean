/-
  Both frontends write three equations for Lblhi in fprio-refused. The literal clause has
  priority 50. The unconditional hi-top clause has priority 250 (edited to 200 below).
  The written hi-ow premise excludes both, even where hi-top has equal or larger priority.
  Adding an explicit number to hi-ow checks the reader and the tie on the same marked axiom.
-/
import KcoreSpec.Parse
import KcoreSpec.TieDefs

open KCore

/-- Edit only the attributes of axioms in the user module. -/
private def editAttrs (edit : List Kore.AppPattern → List Kore.AppPattern)
    (k : Kore.Definition) : Kore.Definition :=
  let sent := fun (s : Kore.Sentence) => match s with
    | .axiom a => .axiom { a with attributes := edit a.attributes }
    | s => s
  { k with modules := k.modules.dropLast ++
      (k.modules.getLast?.map fun m => [{ m with sentences := m.sentences.map sent }]).getD [] }

private def setPriority (from_ to : String) := editAttrs fun attrs => attrs.map fun ap =>
  match ap.head.ident.name, ap.args with
  | "priority", [.string v] => if v == from_ then { ap with args := [.string to] } else ap
  | _, _ => ap

private def markOwise (n : Nat) := editAttrs fun attrs =>
  if AttrsAgree.strArg attrs "label" == some "FPRIO-REFUSED.hi-ow" then
    KoreAML.attrStr "priority" (toString n) :: attrs
  else attrs

private def readFixture (path : String) (edit : Kore.Definition → Kore.Definition := id) :
    IO (Kore.Definition × Definition) := do
  let .ok k := Kore.parseDefinition (← IO.FS.readFile path) | throw <| IO.userError s!"invalid KORE in {path}"
  let k := edit k
  match Parse.parse k with
  | .ok d => return (k, d)
  | .error r => throw <| IO.userError s!"{path}: {repr r}"

/-- The negative premise excludes both the literal 0 and the unconditional sibling.
The two frontends write the disjunction in opposite orders. -/
private def excludesSiblings : Cond → Bool
  | .not (.or (.mem _ (.var 0) (.dv _ (.int 0))) .top)
  | .not (.or .top (.mem _ (.var 0) (.dv _ (.int 0)))) => true
  | _ => false

private def checkHi (path : String) (ow top : Nat) (edit : Kore.Definition → Kore.Definition := id) :
    IO Unit := do
  let (k, d) ← readFixture path edit
  let some (f, fp) := (d.sem.fns.zip d.pres.fns).find? (fun (f, _) => d.sem.symName f.label == "Lblhi")
    | throw <| IO.userError s!"missing Lblhi in {path}"
  let clauses := f.clauses.zip fp.clauses
  let some (owise, _) := clauses.find? (fun (_, cp) => cp.label == some "FPRIO-REFUSED.hi-ow")
    | throw <| IO.userError s!"missing hi-ow in {path}: {repr (fp.clauses.map (·.label))}"
  let some (plain, _) := clauses.find? (fun (_, cp) => cp.label == some "FPRIO-REFUSED.hi-top")
    | throw <| IO.userError s!"missing hi-top in {path}"
  let ranks := f.clauses.map (·.prio)
  let matchesUnconditionally := (match plain.pats with | [.var _] => true | _ => false) &&
    plain.req.isNone && plain.pre.isTop
  unless owise.prio == ow && excludesSiblings owise.pre && plain.prio == top &&
      matchesUnconditionally && ranks.isPerm [50, ow, top] do
    throw <| IO.userError s!"{path}: expected hi-ow {ow} excluding both siblings and hi-top {top}; got {repr f.clauses}"
  let tieRanks := (AttrsAgree.eqnsOf k "Lblhi").map (AttrsAgree.prioOf ·.attributes)
  unless tieRanks.isPerm ranks do
    throw <| IO.userError s!"{path}: tie ranks {tieRanks} disagree with reader ranks {ranks}"

#guard_msgs in
#eval show IO Unit from do
  for path in ["f2-examples/fprio-refused.kore", "f2-examples/fprio-refused.kompile.kore"] do
    checkHi path 200 250
    checkHi path 200 200 (setPriority "250" "200")
    checkHi path 40 250 (markOwise 40)
    checkHi path 200 250 (markOwise 200)
    checkHi path 200 250 (markOwise 250)
    -- All three candidates (200, 220, 240) lie between the siblings at 50 and 250.
    -- The written premise still excludes both siblings at the selected rank of 200.
    checkHi path 200 250 (markOwise 220 ∘ markOwise 240)
  let _ ← readFixture "f2-examples/fprio.kore"
