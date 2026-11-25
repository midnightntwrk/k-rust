/-
  The pin of the forward tie's acceptance (lane L23; TICKETS tie-acceptance-pins).

  `TieCheck.tieCheck` is true on the catalogue's `empty-module` (kompiled.toml, key 1896074343ca…:
  the library's Map, Set and List, no rule), the smallest kompiled text of the catalogue it
  accepts, under the readings `tiecount` runs by default: `ctorNoConfusion` and `functionalAttr`
  of Spec.lean, `appliedRuleBlocks` and `kFreeSequences` of SpecConv.lean. It must never go back to
  false. Under no reading the checker refuses the text; the pin states that too, so that a change
  of what the readings are needed for shows here.

  It reads the tracked raw fixture test/fixtures/kk-empty-module/definition.kore (byte-identical
  kompile output, checked against kompiled.toml by test/fixtures/check-kk.sh), so it is a stage 2
  check. Run from the package root: `lake env lean -j1 test/TiePin.lean`.
-/
import KcoreSpec.Parse
import KcoreSpec.TieCheck

open KCore KCore.TieCheck

/-- `tieCheck` on the text at `path`, under the readings `Rs` and `Cs`. -/
def tieAccepted (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (path : String) : IO Bool := do
  match Kore.parseDefinition (← IO.FS.readFile path) with
  | .error e => throw (IO.userError s!"{path}: KORE read error {e}")
  | .ok k =>
    match Parse.parse k with
    | .error _ => throw (IO.userError s!"{path}: refused by the reader")
    | .ok d => pure (tieCheck Rs Cs k d.sem)

/-- info: empty-module: tieCheck true under the default readings, false under none -/
#guard_msgs in
#eval do
  let p := "test/fixtures/kk-empty-module/definition.kore"
  let a ← tieAccepted [.ctorNoConfusion, .functionalAttr] [.appliedRuleBlocks, .kFreeSequences] p
  let n ← tieAccepted [] [] p
  IO.println s!"empty-module: tieCheck {a} under the default readings, {n} under none"
