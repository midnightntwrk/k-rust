/-
  The pin of the collections' part of the forward tie (lane L23; TICKETS tie-acceptance-pins).

  On the catalogue's `empty-module` (kompiled.toml, key 1896074343ca…: the library's Map, Set and
  List, no rule), `TieCheck.collItems`' own items that no checker certifies, by rule. The three
  no-junk items are certified from kk:t34-collection-values `[ruling.kore]` (2)(a)
  (`CollEntail.noJunk_entailed`), under no reading. Of the 13 axiom items, the three "an element is not the unit" are certified from t34 (2)(c) at
  n = 0, m = 1 with (b)'s right unit (`CollAxEntail.CollAxDatum.entailed`, the checker
  `TieCheck.collAxEntailed`), and the three unit-split items from (a), (b)'s left unit and
  associativity, (c) at 0 and n + m and the unit's one-value sentence (`CollTerms.unitSplit_of`);
  List's two atom items and its decomposition item from (a), (b), (c) and, for the decomposition,
  the one-value sentences of the element and the concatenation (`CollAxList.elemAtom_of`,
  `elemAtomBack_of`, `decomp_of`); Set's atom and decomposition items from (a), (b), (c), the
  element's one-value sentence and kk:t405-hook-attribute `[ruling.kore]` (4)'s two sentences, its
  nilpotence found in the text's theory by the gate (`CollAxSetMap.setElemAtom_of`, `setDecomp_of`).
  Map's atom and decomposition items from (a), (b), (c), the element's one-value sentence and
  kk:t36-map-concat `[ruling.kore]` (2) and (3) (`CollAxSetMap.mapElemAtom_of`, `mapDecomp_of`).
  The pin is `0 uncertified`; it must never go back up.

  It reads the kompiled text outside the repository (the catalogue commits `empty-module`'s key and
  `.k` text, not its `definition.kore`), so it is a stage 2 check and fails where the artifact is
  missing. Run from the package root: `lake env lean -j1 test/CollsPin.lean`.
-/
import KcoreSpec.Parse
import KcoreSpec.TieCheck

open KCore KCore.TieCheck

/-- The kompiled KORE of the KK entry `empty-module` (K 7.1.337, kompile pin `k-7.1.337-4a46d1231473`,
build hash `1896074343ca…`), tracked as a fixture so that the pin reads no machine-local cache. -/
def emptyModule : String :=
  "test/fixtures/kk-empty-module/definition.kore"

/-- The rules of the own collection items of the text at `path` that no checker certifies, under
no reading. -/
def collsUncertified (path : String) : IO (List String) := do
  match Kore.parseDefinition (← IO.FS.readFile path) with
  | .error e => throw (IO.userError s!"{path}: KORE read error {e}")
  | .ok k =>
    match Parse.parse k with
    | .error _ => throw (IO.userError s!"{path}: refused by the reader")
    | .ok d =>
      let c := d.sem
      let G := kgroups (groups [] [] k)
      let X := consIndex c
      pure (((collItems c).filter fun it => own k c it.pat && !(witnessItem G X k c it).isSome).map (·.rule))

/-- info: uncertified 0: Coll-NoJunk 0, Coll-Axiom 0 -/
#guard_msgs in
#eval do
  let u ← collsUncertified emptyModule
  IO.println s!"uncertified {u.length}: Coll-NoJunk {u.count "Coll-NoJunk"}, Coll-Axiom {u.count "Coll-Axiom"}"
