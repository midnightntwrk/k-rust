import KcoreSpec.Parse
import KcoreSpec.SpecConv
import KcoreSpec.TieDefs

namespace KCore.EquationPriorityRead

/-- A hand-written equation of f at every Int argument. The two right sides differ at 1. -/
private def equation (uid rhs : String) (marks : List String) (emptyExclusion := false) : String :=
  let args := r#"\and{R}(\in{SortInt{},R}(X0:SortInt{},VarX:SortInt{}),\top{R}())"#
  let prem := r#"\and{R}(\top{R}(),"# ++ args ++ ")"
  let prem := if emptyExclusion then r#"\and{R}(\not{R}(\bottom{R}()),"# ++ prem ++ ")" else prem
  r#"axiom{R} \implies{R}("# ++ prem ++ r#",\equals{SortInt{},R}(Lblf{}(X0:SortInt{}),\and{SortInt{}}("# ++
    rhs ++ r#",\top{SortInt{}}()))) ["# ++
    ", ".intercalate (("UNIQUE'Unds'ID{}(\"" ++ uid ++ "\")") :: marks) ++ "]"

/-- Use the fixture's declarations and replace just f's equations with the hand-written ones. -/
private def withEquations (base : Kore.Definition) (eqs : List String) : IO Kore.Definition := do
  let added ← IO.ofExcept (Kore.parseDefinition ("[]\nmodule EQUATIONS\n" ++
    "\n".intercalate eqs ++ "\nendmodule []"))
  let some m := base.modules.getLast? | throw (IO.userError "missing fixture module")
  let [a] := added.modules | throw (IO.userError "missing equation module")
  let kept := m.sentences.filter fun s => !(Parse.scanEqn s).any (·.fn == "Lblf")
  return { base with modules := base.modules.dropLast ++ [{m with sentences := kept ++ a.sentences}] }

private def priority (n : Nat) : String := "priority{}(\"" ++ toString n ++ "\")"

private def explicitEntry := "kk:t410-two-priority-attributes"
private def owiseEntry := "kk:t425-eq-owise-beside-another-priority"

/-- The keys of each open equation of f, including a sibling whose guard depends on the clash. -/
private def openKeys (k : Kore.Definition) (eqs : List Spec.EqAx) : List (List String) :=
  eqs.filterMap fun e => match Spec.eqState eqs e with
    | .error why => some ((Spec.EqOpen.state e.ad.index why).keys k)
    | .ok _ => none

private def check (base : Kore.Definition) (marks : List String) (sibling : Option (List String))
    (expected : Except (Parse.RefusalReason × String) (List (Nat × List Nat)))
    (emptyExclusion := false) : IO Unit := do
  let es := equation "first" "VarX:SortInt{}" marks emptyExclusion ::
    sibling.toList.map (equation "second" (r#"\dv{SortInt{}}("0")"#) ·)
  let k ← withEquations base es
  let eqs := (Spec.eqns k).filter (·.fn.ident.name == "Lblf")
  match Parse.parse k, expected with
  | .error r, .error (reason, entry) =>
    unless r.reason == reason && r.detail.contains entry do
      throw (IO.userError s!"{es}: {repr r.reason} {r.detail}")
    if sibling.isSome then
      let points := openKeys k eqs
      let keys := if entry == explicitEntry then
        [entry ++ "#priority-smaller", entry ++ "#priority-larger"] else [entry]
      unless !points.isEmpty && points.all (· == keys) do
        throw (IO.userError s!"{es}: expected spec keys {keys}, got {points}")
  | .ok d, .ok want =>
    let some f := d.sem.fns.find? (fun f => d.sem.symName f.label == "Lblf")
      | throw (IO.userError "missing f")
    let got := f.clauses.map fun cl => (cl.prio, (Faithful.lowerClauses f cl).map (·.prio))
    unless got == want do throw (IO.userError s!"{es}: expected {want}, got {got}")
    let rank := fun (e : Spec.EqAx) => (Spec.numOf e.ad.ax.attributes).least
    let guards := eqs.mapM fun e => (Spec.eqState eqs e).toOption.map fun cs => (rank e, cs.map rank)
    unless guards == some want do throw (IO.userError s!"{es}: expected spec guards {want}, got {guards}")
    unless AttrsAgree.prios k d do throw (IO.userError s!"{es}: tie disagrees with the reader's priorities")
  | .error r, .ok _ => throw (IO.userError s!"{es}: {repr r.reason} {r.detail}")
  | .ok _, .error reason => throw (IO.userError s!"{es}: expected {repr reason}, read equations")

#eval show IO Unit from do
  let base ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile
    "f2-examples/c3-eq-prio-total-comp.kompile.kore"))
  for marks in [[priority 60, priority 40], [priority 40, priority 60]] do
    for n in [50, 40, 60] do
      check base marks (some [priority n]) (.error (.priorityConflict, explicitEntry))
    check base marks none (.ok [(40, [])])
    check base marks (some [priority 70]) (.ok [(40, []), (70, [40])])
    -- Both equations move together under the two uniform readings.
    check base marks (some [priority 50, priority 70]) (.ok [(40, []), (50, [40])])
    -- The sibling's single explicit number beside owise is already decided at 40.
    check base marks (some ["owise{}()", priority 40]) (.error (.priorityConflict, explicitEntry))
  check base [priority 210, priority 230] (some ["owise{}()", priority 250])
    (.ok [(210, [200]), (200, [])])
  -- The sibling at 210 lies between owise's 200 and the explicit numbers.
  let marks := [priority 300, "owise{}()", priority 250]
  check base marks none (.ok [(200, [])])
  check base marks (some [priority 210]) (.error (.priorityConflict, owiseEntry))
  check base marks none (.ok [(200, [])]) (emptyExclusion := true)
  check base ["owise{}()", priority 40] (some [priority 50]) (.ok [(40, []), (50, [40])])
  check base ["owise{}()", priority 40] (some [priority 30]) (.ok [(40, [30]), (30, [])])
  -- OwisePriority.lean also checks the written negative premise with two excluded siblings.
  for n in [40, 250] do
    check base ["owise{}()", priority n] none (.ok [(min n 200, [])]) (emptyExclusion := true)

end KCore.EquationPriorityRead
