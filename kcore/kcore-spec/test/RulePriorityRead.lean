/-
  The reader's read of a rewrite axiom's number (`Parse.priorityGuard`, `Parse.rulePrio`): the
  number `Spec.numOf` gives its marks, read at the least stated one where `spec k`'s competitor
  test (`Spec.below`) orders every pair of the text's rules alike under every uniform reading, and
  refused `priorityConflict` where a pair is open. Run from the package root:
  `lake env lean -j1 test/RulePriorityRead.lean`.

  The text: `f2-examples/c3-rule-prio-owise.kompile.kore`, whose two rewrite axioms stand at one
  sort; each case gives the two axioms their priority marks in memory (their own removed).
  - {40, 60} beside {50, 70}: read at 40 and 50 (both readings of
    kk:t410-two-priority-attributes order them alike);
  - {40, 60} beside {50}: refused (kk:t410-two-priority-attributes);
  - owise beside 40, beside a rule of 50: refused (kk:t424-rewrite-owise-beside-another-priority);
    beside a rule of 30, or of 200: read at 40;
  - `priority{}("-1")` and `priority{}("")` beside another rule: refused
    (kk:t409-priority-not-numeral), never read at 50 or 0;
  - one number each, and "060": read as before.
-/
import KcoreSpec.Account
import KcoreSpec.RefusalKind

open KCore

/-- The user module's rewrite axioms with their priority marks replaced: the i-th gets `marks[i]`. -/
def withMarksRPR (marks : List (List Kore.AppPattern)) (k : Kore.Definition) : Kore.Definition :=
  let go := fun (acc : List Kore.Sentence × Nat) (s : Kore.Sentence) => match s with
    | .axiom a => match a.pattern with
      | .rewrites .. =>
        let kept := a.attributes.filter fun ap => ap.head.ident.name != "priority" && ap.head.ident.name != "owise"
        (acc.1 ++ [.axiom { a with attributes := kept ++ marks.getD acc.2 [] }], acc.2 + 1)
      | _ => (acc.1 ++ [s], acc.2)
    | s => (acc.1 ++ [s], acc.2)
  { k with modules := k.modules.dropLast ++
      (k.modules.getLast?.map fun m => [{ m with sentences := (m.sentences.foldl go ([], 0)).1 }]).getD [] }

def verdictRPR (marks : List (List Kore.AppPattern)) : IO String := do
  match Kore.parseDefinition (← IO.FS.readFile "f2-examples/c3-rule-prio-owise.kompile.kore") with
  | .error e => return s!"KORE read error {e}"
  | .ok k => return match Parse.parse (withMarksRPR marks k) with
    | .error r => s!"refused {r.reason.name} ({r.reason.kind.name}, {r.reason.ticket}): {r.detail}"
    | .ok d => s!"read, prio {d.sem.rules.map (·.prio)}, written {d.pres.rules.map (·.prioAttr)}"

def pRPR (n : String) : Kore.AppPattern := KoreAML.attrStr "priority" n
def owRPR : Kore.AppPattern := KoreAML.attr "owise"

/--
info: 40,60 | 50,70: read, prio [40, 50], written [true, true]
40,60 | 50: refused priorityConflict (unsupported, exec-open-answers): a \rewrites axiom stating the numbers [40, 60] (kk:t410-two-priority-attributes) beside one of its sort stating the number 50: the readings of the marks order the two rules differently, and no sentence of the text chooses between them
50 | 60,40: refused priorityConflict (unsupported, exec-open-answers): a \rewrites axiom stating the numbers [60, 40] (kk:t410-two-priority-attributes) beside one of its sort stating the number 50: the readings of the marks order the two rules differently, and no sentence of the text chooses between them
owise,40 | none: refused priorityConflict (unsupported, exec-open-answers): a \rewrites axiom stating owise (200) beside priority [40] (kk:t424-rewrite-owise-beside-another-priority) beside one of its sort stating the number 50: the readings of the marks order the two rules differently, and no sentence of the text chooses between them
owise,40 | 30: read, prio [40, 30], written [true, true]
owise,40 | 200: refused priorityConflict (unsupported, exec-open-answers): a \rewrites axiom stating owise (200) beside priority [40] (kk:t424-rewrite-owise-beside-another-priority) beside one of its sort stating the number 200: the readings of the marks order the two rules differently, and no sentence of the text chooses between them
owise,250 | 50: read, prio [200, 50], written [true, true]
-1 | none: refused priorityConflict (unsupported, exec-open-answers): a \rewrites axiom stating a priority attribute that is no decimal numeral (kk:t409-priority-not-numeral) beside one of its sort stating the number 50: the readings of the marks order the two rules differently, and no sentence of the text chooses between them
empty | none: refused priorityConflict (unsupported, exec-open-answers): a \rewrites axiom stating a priority attribute that is no decimal numeral (kk:t409-priority-not-numeral) beside one of its sort stating the number 50: the readings of the marks order the two rules differently, and no sentence of the text chooses between them
060 | owise: read, prio [60, 200], written [true, false]
40 | owise: read, prio [40, 200], written [true, false]
-/
#guard_msgs in
#eval show IO Unit from do
  IO.println s!"40,60 | 50,70: {← verdictRPR [[pRPR "40", pRPR "60"], [pRPR "50", pRPR "70"]]}"
  IO.println s!"40,60 | 50: {← verdictRPR [[pRPR "40", pRPR "60"], [pRPR "50"]]}"
  IO.println s!"50 | 60,40: {← verdictRPR [[pRPR "50"], [pRPR "60", pRPR "40"]]}"
  IO.println s!"owise,40 | none: {← verdictRPR [[owRPR, pRPR "40"], []]}"
  IO.println s!"owise,40 | 30: {← verdictRPR [[owRPR, pRPR "40"], [pRPR "30"]]}"
  IO.println s!"owise,40 | 200: {← verdictRPR [[owRPR, pRPR "40"], [pRPR "200"]]}"
  IO.println s!"owise,250 | 50: {← verdictRPR [[owRPR, pRPR "250"], [pRPR "50"]]}"
  IO.println s!"-1 | none: {← verdictRPR [[pRPR "-1"], []]}"
  IO.println s!"empty | none: {← verdictRPR [[pRPR ""], []]}"
  IO.println s!"060 | owise: {← verdictRPR [[pRPR "060"], [owRPR]]}"
  IO.println s!"40 | owise: {← verdictRPR [[pRPR "40"], [owRPR]]}"
