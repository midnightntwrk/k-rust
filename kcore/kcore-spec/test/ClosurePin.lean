/-
  The pin of the closure's part of the forward tie (lane L24c; TICKETS tie-acceptance-pins).

  On the catalogue's `empty-module` (the tracked fixture; no rule), the closure's item, if own, is
  certified: family 1 does not certify it (`TieCheck.closureOK`), the closure family does
  (`TieCheck.closureEntailed`, sound by `ClosureEntail.closureEntailed_sound`), and `tieCheck`
  counts it (`TieCheck.closurePass`, `closureWitness`). So the closure's part has 0 uncertified
  items; it must never go back up. On `t105-concrete-rule` (one rule) the family's match at the top
  cell's sort certifies it (`TieCheck.closureMatched`: the three gates and `ClosureEntail.topMatch`,
  sound by `ClosureEntail.topMatch_sound`), under no reading: 0 uncertified items there too.

  It reads tracked kompiled texts (`test/fixtures/check-kk.sh` checks them against kompiled.toml),
  so it is a stage 2 check. Run from the package root: `lake env lean -j1 test/ClosurePin.lean`.
-/
import KcoreSpec.Parse
import KcoreSpec.ClosureEntail

open KCore KCore.TieCheck KCore.ClosureEntail

/-- Of the closure's item of the text at `path`, under no reading: whether it is own, whether
family 1 certifies it, whether the closure family does (no rule; the match), the family's gates, and the number of
uncertified items of the closure's part. -/
def closureReport (path : String) : IO String := do
  match Kore.parseDefinition (← IO.FS.readFile path) with
  | .error e => throw (IO.userError s!"{path}: KORE read error {e}")
  | .ok k =>
    match Parse.parse k with
    | .error _ => throw (IO.userError s!"{path}: refused by the reader")
    | .ok d =>
      let c := d.sem
      let it := Faithful.stepClosureItem c
      let isOwn := own k c it.pat
      let fam1 := (witnessItem (kgroups (groups [] [] k)) (consIndex c) k c it).isSome
      let fam := closureEntailed k
      let w := closureWitness (kgroups (groups [] [] k)) (consIndex c) [] k c
      let unc := if isOwn && w.isNone then 1 else 0
      pure s!"own {isOwn}, family 1 {fam1}, closure family {fam}, match {closureMatched [] k c}, passes {closurePass [] [] k c}, gates {gates [] k c}, uncertified {unc}"

/--
info: empty-module: own true, family 1 false, closure family true, match true, passes true, gates true, uncertified 0
t105-concrete-rule: own true, family 1 false, closure family false, match true, passes true, gates true, uncertified 0
-/
#guard_msgs in
#eval do
  IO.println s!"empty-module: {← closureReport "test/fixtures/kk-empty-module/definition.kore"}"
  IO.println s!"t105-concrete-rule: {← closureReport "test/fixtures/kk-t105-concrete-rule/definition.kore"}"
