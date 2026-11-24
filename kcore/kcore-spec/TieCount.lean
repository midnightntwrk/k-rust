/-
  `lake exe tiecount [--readings=KEY,…] FILE…`: for each KORE text, one JSON line on what the forward
  tie's checker (`KCore.TieCheck.tieCheck`, KcoreSpec/TieCheck.lean) decides on it, part by part.

  - `read`: `ok`, `read-error` (the KORE does not parse) or `refused` (the reader refuses it). A
    refused text carries `refusals`: each refusal's reason (`RefusalReason.name`) and kind
    (`RefusalReason.kind`, `no-meaning` or `unsupported`), as `kcore gen --refusals-json` prints them.
  - `readings`: the finite readings `tieCheck` is run under, `Spec.lean`'s (`ReadingId`) and the
    conventions' (`ConvReading`). Default: `kk:t396#no-confusion`, `kk:t397#functional-axiom`,
    `kk:t03#applied-blocks`, `kk:t104#free-sequences` (no placeholder, and one of the two t03
    alternatives). `--readings=` with no key runs under none.
  - `detachedB`: the detached names' check, at `detSorts`/`detSyms` (their counts in `detached`).
  - `sources`: the number of sentences of each source of `textSentences` (`TieCheck.groups`).
  - `parts`: for each finite part of `Γc c ∪ Γstep c` (`TieCheck.parts`): its items, those naming a
    detached name (not `Γown`'s, not checked), the own items family 1 certifies, by checker
    (`renEq`, `renLe`) and by the source that certifies them (`by_source`: the first source, in
    the order of `sources`, with a sentence that certifies the item, so a reading is counted only
    where neither `spec` nor `conv` certifies it: the readings the item needs), the own items it
    does not certify, and up to 3 labels of those.
  - `first_uncertified`: the first own item family 1 does not certify, its part, rule and label.
  - `accepted`: `tieCheck`, computed from the witnesses (`TieCheck.tieCheck_eq_witness`).
  - `step_open`: `SpecConv.stepOpen`, the step sentences in neither spec nor a reading: a rule by its
    axiom index and why, or the closure at a sort.
  - `schemas`: the schema hypotheses `tieForwardOwn_of` takes. `SchemaDvArity` and `SchemaDomains`
    always have own premises. `SchemaFallback` is reported `empty` only when the semantics has no
    function and every interpreted hook is detached (then every fallback premise names a detached
    name); otherwise `applies`, an over-approximation.
  - `ms`: wall time of the text, in milliseconds; `ms_read` of it the reading, `ms_tie` the tie.
-/
import KcoreSpec.Parse
import KcoreSpec.Account
import KcoreSpec.RefusalKind
import KcoreSpec.TieCheck
import Lean.Data.Json

open Lean KCore KCore.TieCheck

namespace TieCount

/-- A chosen finite reading of either list. -/
inductive Key where
  | spec (R : Spec.ReadingId)
  | conv (C : Spec.ConvReading)

def allKeys : List Key :=
  [.spec .t396NoConfusion, .spec .t397FunctionalAxiom,
   .conv .t03AppliedBlocks, .conv .t03UndefinedRhs, .conv .t104FreeSequences,
   .conv .t400OneValue, .conv .t400AtLeastOne, .conv .t407OverloadEqual,
   .conv .t407OverloadEqualCoveredOnly, .conv .t407Distinct, .conv .t407AsWritten]

def Key.key : Key → String
  | .spec R => R.key
  | .conv C => C.key

def keyOf? (s : String) : Option Key := allKeys.find? (·.key == s)

def defaultKeys : List Key :=
  [.spec .t396NoConfusion, .spec .t397FunctionalAxiom, .conv .t03AppliedBlocks, .conv .t104FreeSequences]

def specOf : Key → Option Spec.ReadingId
  | .spec R => some R
  | .conv _ => none

def convOf : Key → Option Spec.ConvReading
  | .conv C => some C
  | .spec _ => none

def whyName : Spec.OpenWhy → String
  | .clash ns => s!"clash {ns}"
  | .unread => "unread"
  | .form => "form"
  | .dependsOn i => s!"depends-on {i}"

def stepOpenJson : Spec.StepOpen → Json
  | .rule i w => Json.mkObj [("rule", toJson i), ("why", toJson (whyName w))]
  | .closure S => Json.mkObj [("closure", toJson (Kore.Printer.sort S))]
  | .config w => Json.mkObj [("config", toJson (reprStr w))]

/-- The counts of a list of names, in order of first occurrence. -/
def countsJson (ns : List String) : Json :=
  Json.mkObj (ns.eraseDups.map fun n => (n, toJson (ns.count n)))

/-- A part's row, and its first uncertified own item. Each own item's witness is computed once. -/
def partJson (k : Kore.Definition) (c : Semantics) (G : List (String × List KP))
    (p : String × List KoreAML.Item) : Json × Option (String × KoreAML.Item) :=
  let ownIts := p.2.filter fun it => own k c it.pat
  let ws := ownIts.map fun it => (it, witness G (kp it.pat))
  let ok := ws.filterMap (·.2)
  let bad := (ws.filter (·.2.isNone)).map (·.1)
  (Json.mkObj [("items", toJson p.2.length), ("detached", toJson (p.2.length - ownIts.length)),
    ("certified", toJson ok.length),
    ("renEq", toJson (ok.filter (·.2 == .renEq)).length),
    ("renLe", toJson (ok.filter (·.2 == .renLe)).length),
    ("by_source", countsJson (ok.map (·.1))),
    ("uncertified", toJson bad.length),
    ("labels", toJson ((bad.take 3).map fun it => (it.label.take 200).toString))],
   bad.head?.map (p.1, ·))

def run (Ks : List Key) (file : String) : IO Json := do
  let t0 ← IO.monoMsNow
  let Rs := Ks.filterMap specOf
  let Cs := Ks.filterMap convOf
  let base : List (String × Json) :=
    [("file", toJson file), ("readings", toJson (Ks.map (·.key)))]
  let text ← IO.FS.readFile file
  match Kore.parseDefinition text with
  | .error e =>
    return Json.mkObj (base ++ [("read", toJson "read-error"), ("reason", toJson (e.take 160).toString)])
  | .ok k =>
  match Parse.parse k with
  | .error r =>
    let rs := Parse.refusals k
    return Json.mkObj (base ++ [("read", toJson "refused"), ("reason", toJson (r.toText.take 160).toString),
      ("refusals", Json.arr (rs.map fun r => Json.mkObj [("reason", toJson r.reason.name),
        ("kind", toJson r.reason.kind.name)]).toArray)])
  | .ok d =>
    let c := d.sem
    let t1 ← IO.monoMsNow
    let gs := groups Rs Cs k
    let G := kgroups gs
    let det := detachedB c (detSorts k) (detSyms k)
    let ps := (parts c).map fun p => (p.1, partJson k c G p)
    let first := ps.findSome? (·.2.2)
    -- `tieCheck Rs Cs k c`, by `tieCheck_eq_witness`: every own item has a witness
    let acc := det && first.isNone
    let fbEmpty := c.allFns.isEmpty && hookSigs.all fun h => (detSyms k).contains h.name
    let firstJ : Json := match first with
      | some (n, it) => Json.mkObj [("part", toJson n), ("rule", toJson it.rule),
          ("label", toJson (it.label.take 200).toString)]
      | none => Json.null
    let stepOpenJ := Json.arr ((Spec.stepOpen k).map stepOpenJson).toArray
    let rest : List (String × Json) := [("read", toJson "ok"), ("detachedB", toJson det),
      ("detached", Json.mkObj [("sorts", toJson (detSorts k).length), ("syms", toJson (detSyms k).length)]),
      ("sources", Json.mkObj (gs.map fun g => (g.1, toJson g.2.length))),
      ("parts", Json.mkObj (ps.map fun p => (p.1, p.2.1))),
      ("first_uncertified", firstJ),
      ("accepted", toJson acc),
      ("step_open", stepOpenJ),
      ("schemas", Json.mkObj [("SchemaDvArity", toJson "applies"), ("SchemaDomains", toJson "applies"),
        ("SchemaFallback", toJson (if fbEmpty then "empty" else "applies"))])]
    -- the row is computed before the clock is read: the branch reads it
    if (Json.mkObj rest).compress.isEmpty then IO.eprintln s!"{file}: empty row"
    let t2 ← IO.monoMsNow
    return Json.mkObj (base ++ rest ++
      [("ms", toJson (t2 - t0)), ("ms_read", toJson (t1 - t0)), ("ms_tie", toJson (t2 - t1))])

end TieCount

def main (argv : List String) : IO UInt32 := do
  let (flags, files) := argv.partition (·.startsWith "--readings=")
  let mut Ks := TieCount.defaultKeys
  for f in flags do
    let keys := ((f.drop "--readings=".length).toString.splitOn ",").filter (· ≠ "")
    match keys.mapM TieCount.keyOf? with
    | some ks => Ks := ks
    | none => IO.eprintln s!"unknown reading in {f}"; return 2
  for f in files do
    let j ← TieCount.run Ks f
    IO.println j.compress
    (← IO.getStdout).flush
  return 0
