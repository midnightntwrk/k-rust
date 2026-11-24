/-
  `lake exe tiecount [--readings=KEY,…] FILE…`: for each KORE text, one JSON line on what the forward
  tie's checker (`KCore.TieCheck.tieCheck`, KcoreSpec/TieCheck.lean) decides on it, part by part.

  - `read`: `ok`, `read-error` (the KORE does not parse) or `refused` (the reader refuses it, with
    its reason).
  - `readings`: the finite readings `tieCheck` is run under (default: `kk:t396#no-confusion` and
    `kk:t397#functional-axiom`; `--readings=` with no key runs under none).
  - `detachedB`: the detached names' check, at `detSorts`/`detSyms` (their counts in `detached`).
  - `parts`: for each finite part of `Γc c ∪ Γstep c` (`TieCheck.parts`): its items, those naming a
    detached name (not `Γown`'s, not checked), the own items family 1 certifies, those it does not,
    and up to 3 labels of the uncertified ones.
  - `first_uncertified`: the first own item family 1 does not certify, its part, rule and label.
  - `accepted`: `tieCheck` itself.
  - `schemas`: the schema hypotheses `tieForwardOwn_of` takes. `SchemaDvArity` and `SchemaDomains`
    always have own premises. `SchemaFallback` is reported `empty` only when the semantics has no
    function and every interpreted hook is detached (then every fallback premise names a detached
    name); otherwise `applies`, an over-approximation.
  - `ms`: wall time of the text, in milliseconds.
-/
import KcoreSpec.Parse
import KcoreSpec.Account
import KcoreSpec.TieCheck
import Lean.Data.Json

open Lean KCore KCore.TieCheck

namespace TieCount

def readingOf? (s : String) : Option Spec.ReadingId :=
  [Spec.ReadingId.t396NoConfusion, .t397FunctionalAxiom, .t35SilentHook].find? (·.key == s)

def defaultReadings : List Spec.ReadingId := [.t396NoConfusion, .t397FunctionalAxiom]

def partJson (k : Kore.Definition) (c : Semantics) (S : List KoreAML.Item)
    (p : String × List KoreAML.Item) : Json × Option (String × KoreAML.Item) :=
  let ownIts := p.2.filter fun it => own k c it.pat
  let bad := ownIts.filter fun it => !certify1 S it.pat
  (Json.mkObj [("items", toJson p.2.length), ("detached", toJson (p.2.length - ownIts.length)),
    ("certified", toJson (ownIts.length - bad.length)), ("uncertified", toJson bad.length),
    ("labels", toJson ((bad.take 3).map (·.label)))],
   bad.head?.map (p.1, ·))

def run (Rs : List Spec.ReadingId) (file : String) : IO Json := do
  let t0 ← IO.monoMsNow
  let base : List (String × Json) :=
    [("file", toJson file), ("readings", toJson (Rs.map (·.key)))]
  let text ← IO.FS.readFile file
  match Kore.parseDefinition text with
  | .error e =>
    return Json.mkObj (base ++ [("read", toJson "read-error"), ("reason", toJson (e.take 160).toString)])
  | .ok k =>
  match Parse.parse k with
  | .error r =>
    return Json.mkObj (base ++ [("read", toJson "refused"), ("reason", toJson (r.toText.take 160).toString)])
  | .ok d =>
    let c := d.sem
    let S := textSentences Rs k
    let det := detachedB c (detSorts k) (detSyms k)
    let ps := (parts c).map fun p => (p.1, partJson k c S p)
    let first := ps.findSome? (·.2.2)
    let acc := tieCheck Rs k c
    let fbEmpty := c.allFns.isEmpty && hookSigs.all fun h => (detSyms k).contains h.name
    let firstJ : Json := match first with
      | some (n, it) => Json.mkObj [("part", toJson n), ("rule", toJson it.rule),
          ("label", toJson (it.label.take 200).toString)]
      | none => Json.null
    let t1 ← IO.monoMsNow
    return Json.mkObj (base ++ [("read", toJson "ok"), ("detachedB", toJson det),
      ("detached", Json.mkObj [("sorts", toJson (detSorts k).length), ("syms", toJson (detSyms k).length)]),
      ("text_sentences", toJson S.length),
      ("parts", Json.mkObj (ps.map fun p => (p.1, p.2.1))),
      ("first_uncertified", firstJ),
      ("accepted", toJson acc),
      ("schemas", Json.mkObj [("SchemaDvArity", toJson "applies"), ("SchemaDomains", toJson "applies"),
        ("SchemaFallback", toJson (if fbEmpty then "empty" else "applies"))]),
      ("ms", toJson (t1 - t0))])

end TieCount

def main (argv : List String) : IO UInt32 := do
  let (flags, files) := argv.partition (·.startsWith "--readings=")
  let mut Rs := TieCount.defaultReadings
  for f in flags do
    let keys := ((f.drop "--readings=".length).toString.splitOn ",").filter (· ≠ "")
    match keys.mapM TieCount.readingOf? with
    | some rs => Rs := rs
    | none => IO.eprintln s!"unknown reading in {f}"; return 2
  for f in files do
    let j ← TieCount.run Rs f
    IO.println j.compress
    (← IO.getStdout).flush
  return 0
