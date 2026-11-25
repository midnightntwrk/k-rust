/-
  A rewrite axiom carrying `owise{}()` beside `priority{}("n")` states two numbers, 200 and n
  (`Spec.numOf`). Alone at its sort no sentence's form depends on which holds
  (kk:t213-rule-owise-prio40, kk:c61-rule-owise-prio40-only), and the reader reads it at the least
  of the two (`Parse.rulePrio`); beside another rule of its sort that the two readings order
  differently the text is refused `priorityConflict` (test/RulePriorityRead.lean).
  Run from the package root: `lake env lean test/RuleOwisePrio.lean`.

  The text: `f2-examples/ens.kompile.kore` (K 7.1.337's), whose one rewrite axiom `ENS.go` carries
  no priority mark, given in memory:
  - `owise{}()` and `priority{}("40")`, in either order: read, number 40;
  - `owise{}()` and `priority{}("200")`: read, number 200;
  - controls: `priority{}("40")` alone (40), `owise{}()` alone (200), neither (50).
  For each text read, the emitted rewrite axiom's priority marks (`Definition.emit`): a rule read
  from `priority{}` is written with `priority{}` alone, at the number read (the `owise` mark not
  written).
For each text read, the tie's attribute check of the rules' numbers (`AttrsAgree.prios`, through
`AttrsAgree.rewritePrioOf`) holds: it reads the axiom's number as the reader does (`Spec.numOf`, at
its least), so owise beside priority 40 agrees at 40.
-/
import KcoreSpec.Account
import KcoreSpec.TieDefs

open KCore

/-- The user module's rewrite axioms with `extra` appended to their attributes. -/
def withRuleAttrsROP (extra : List Kore.AppPattern) (k : Kore.Definition) : Kore.Definition :=
  let sent := fun (s : Kore.Sentence) => match s with
    | .axiom a => match a.pattern with
      | .rewrites .. => .axiom { a with attributes := a.attributes ++ extra }
      | _ => s
    | s => s
  { k with modules := k.modules.dropLast ++
      (k.modules.getLast?.map fun m => [{ m with sentences := m.sentences.map sent }]).getD [] }

/-- The priority marks among attributes: `owise` and `priority n`, or `none`. -/
def prioMarksROP (as : List Kore.AppPattern) : String :=
  let ms := as.filterMap fun ap => match ap.head.ident.name, ap.args with
    | "owise", [] => some "owise"
    | "priority", [.string v] => some s!"priority {v}"
    | _, _ => none
  if ms.isEmpty then "none" else ", ".intercalate ms

/-- The reader's verdict on `ens.kompile.kore` with `extra` on its rewrite axiom: its refusal, or
the rules' priorities and the emitted rewrite axioms' priority marks. -/
def verdictROP (extra : List Kore.AppPattern) : IO String := do
  match Kore.parseDefinition (← IO.FS.readFile "f2-examples/ens.kompile.kore") with
  | .error e => return s!"KORE read error {e}"
  | .ok k => return match Parse.parse (withRuleAttrsROP extra k) with
    | .error r => s!"refused {r.reason.name}: {r.detail}"
    | .ok d =>
      let rws := ((d.emit.modules.getLast?.map (·.sentences)).getD []).filterMap fun s => match s with
        | .axiom a => match a.pattern with
          | .rewrites .. => some (prioMarksROP a.attributes)
          | _ => none
        | _ => none
      s!"read, prio {d.sem.rules.map (·.prio)}, emitted [{"; ".intercalate rws}]"

/--
info: owise, priority 40: read, prio [40], emitted [priority 40]
priority 40, owise: read, prio [40], emitted [priority 40]
owise, priority 200: read, prio [200], emitted [priority 200]
priority 40: read, prio [40], emitted [priority 40]
owise: read, prio [200], emitted [owise]
neither: read, prio [50], emitted [none]
-/
#guard_msgs in
#eval show IO Unit from do
  IO.println s!"owise, priority 40: {← verdictROP [KoreAML.attr "owise", KoreAML.attrStr "priority" "40"]}"
  IO.println s!"priority 40, owise: {← verdictROP [KoreAML.attrStr "priority" "40", KoreAML.attr "owise"]}"
  IO.println s!"owise, priority 200: {← verdictROP [KoreAML.attr "owise", KoreAML.attrStr "priority" "200"]}"
  IO.println s!"priority 40: {← verdictROP [KoreAML.attrStr "priority" "40"]}"
  IO.println s!"owise: {← verdictROP [KoreAML.attr "owise"]}"
  IO.println s!"neither: {← verdictROP []}"

/-- The tie's attribute check of the rules' numbers on `ens.kompile.kore` with `extra` on its
rewrite axiom, where the reader reads it. -/
def priosROP (extra : List Kore.AppPattern) : IO String := do
  match Kore.parseDefinition (← IO.FS.readFile "f2-examples/ens.kompile.kore") with
  | .error e => return s!"KORE read error {e}"
  | .ok k =>
    let t := withRuleAttrsROP extra k
    return match Parse.parse t with
    | .error r => s!"refused {r.reason.name}"
    | .ok d => s!"prio {d.sem.rules.map (·.prio)}, prios {AttrsAgree.prios t d}"

/--
info: owise, priority 40: prio [40], prios true
priority 40, owise: prio [40], prios true
owise, priority 200: prio [200], prios true
owise: prio [200], prios true
-/
#guard_msgs in
#eval show IO Unit from do
  IO.println s!"owise, priority 40: {← priosROP [KoreAML.attr "owise", KoreAML.attrStr "priority" "40"]}"
  IO.println s!"priority 40, owise: {← priosROP [KoreAML.attrStr "priority" "40", KoreAML.attr "owise"]}"
  IO.println s!"owise, priority 200: {← priosROP [KoreAML.attr "owise", KoreAML.attrStr "priority" "200"]}"
  IO.println s!"owise: {← priosROP [KoreAML.attr "owise"]}"
