/-
  The pin of the functions' part of the forward tie (lane L26; TICKETS tie-acceptance-pins).

  On the catalogue's `empty-module` (the tracked fixture; the prelude's sort predicates, 13 of
  them with an `[owise]` equation), every own item of the `fns` part is certified, under no
  reading. The 13 `[owise]` items are certified by `renLe` from spec's restricted sentences
  (kk:t12-eq-priority-owise `[ruling.kore]`, `Spec.eqAxiom?`), through the one-point step
  (`OnePoint.forcedBy_interp`; test/FnsOwiseDiagnosis.lean prints one pair). So the `fns` part has 0
  uncertified items; it must never go back up.

  It reads a tracked kompiled text (`test/fixtures/check-kk.sh` checks it against kompiled.toml),
  so it is a stage 2 check. Run from the package root: `lake env lean -j1 test/FnsPin.lean`.
-/
import KcoreSpec.Parse
import KcoreSpec.TieCheck

open KCore KCore.TieCheck KCore.Faithful

/-- Of the `fns` part of the text at `path`, under no reading: its own items, those `renLe`
certifies (and `renEq` does not), and those no checker certifies. -/
def fnsReport (path : String) : IO String := do
  match Kore.parseDefinition (← IO.FS.readFile path) with
  | .error e => throw (IO.userError s!"{path}: KORE read error {e}")
  | .ok k =>
    match Parse.parse k with
    | .error _ => throw (IO.userError s!"{path}: refused by the reader")
    | .ok d =>
      let c := d.sem
      let G := kgroups (groups [] [] k)
      let X := consIndex c
      let ws := ((fnItems c).filter fun (it : KoreAML.Item) => own k c it.pat).map fun it => witnessItem G X k c it
      let le := ws.filter fun w => w.map (·.2) == some Checker.renLe
      pure s!"own {ws.length}, renLe {le.length}, uncertified {(ws.filter (·.isNone)).length}"

/-- info: empty-module fns: own 27, renLe 13, uncertified 0 -/
#guard_msgs in
#eval do
  IO.println s!"empty-module fns: {← fnsReport "test/fixtures/kk-empty-module/definition.kore"}"
