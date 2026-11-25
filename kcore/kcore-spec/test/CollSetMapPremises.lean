/-
  Whether family 1 certifies the finite sentences the Set and Map atom and decomposition items are
  read from (lane L23l), on the catalogue's `empty-module` (the fixture test/CollsPin.lean reads),
  under no reading. Per Set and Map datum of the text, the source of each premise, `none` where
  family 1 certifies none:

  - `comm`: kk:t34-collection-values `[ruling.kore]` (2)(b)'s commutativity;
  - `elemFun`: the element symbol's one-value sentence (`ConsEntail.funPrem`);
  - `disjoint`: kk:t405-hook-attribute `[ruling.kore]` (4)'s sentence at no common element at a set,
    kk:t36-map-concat `[ruling.kore]` (3) at a map;
  - `sharedKey`: kk:t36-map-concat `[ruling.kore]` (2), at a map only.

  SET.concat's nilpotence is a schema's sentence (`Spec.hookSentences`), not family 1's: the last
  line counts the declarations named the datum's concatenation, in t405's reach, whose nilpotence
  sentence is `CollAxSetMap.nilpotentPrem` at the datum's names (the gate an item's datum takes).
  Run from the package root: `lake env lean -j1 test/CollSetMapPremises.lean`.
-/
import KcoreSpec.Parse
import KcoreSpec.TieCheck
import KcoreSpec.CollAxSetMap

open KCore KCore.TieCheck

def probe (path : String) : IO Unit := do
  match Kore.parseDefinition (← IO.FS.readFile path) with
  | .error e => throw (IO.userError s!"{path}: KORE read error {e}")
  | .ok k =>
    match Parse.parse k with
    | .error _ => throw (IO.userError s!"{path}: refused by the reader")
    | .ok d =>
      let c := d.sem
      let G := kgroups (groups [] [] k)
      let src (φ : KoreAML.P) : Option String := (witness G (kp φ)).map (·.1)
      let img (key : String) (ax : Kore.Axiom) : KoreAML.P := (Spec.readingItem k key ax).pat
      for d in (collAxData c).filter fun d => d.kind == .elemNotUnit && d.dom != "LIST.List" do
        let comm := src (img "kk:t34-collection-values" ((Spec.collOrderAxs d.at).getD 3 default))
        let ef := src (ConsEntail.funPrem d.S (.ctor ⟨d.e, CollDistinctSem.itemSorts d.at, d.S⟩))
        let dj := if d.dom = "MAP.Map" then src (img "kk:t36-map-concat" (Spec.mapDisjointAx d.at))
          else src (img "kk:t405-hook-attribute" (Spec.setDisjointAx d.at))
        let sk := if d.dom = "MAP.Map" then src (img "kk:t36-map-concat" (Spec.mapSharedKeyAx d.at)) else none
        IO.println s!"{d.dom} gate {d.gate k}: comm {comm}, elemFun {ef}, disjoint {dj}, sharedKey {sk}"
        if d.dom = "SET.Set" then
          let np := (Spec.symDecls k).filter fun s => s.name == d.cc && Spec.hookReach? k s == some .spec &&
            ((Spec.nilpotentAxiom? k s).map fun ax => Rename.renEqB (img "kk:t405-hook-attribute" ax)
              (CollAxSetMap.nilpotentPrem d.S "KItem" d.e d.cc)) == some true
          IO.println s!"SET.Set nilpotence: {np.length} declaration in t405's reach whose sentence is nilpotentPrem"

/--
info: MAP.Map gate true: comm (some conv), elemFun (some spec), disjoint (some conv), sharedKey (some conv)
SET.Set gate true: comm (some conv), elemFun (some spec), disjoint (some conv), sharedKey none
SET.Set nilpotence: 1 declaration in t405's reach whose sentence is nilpotentPrem
-/
#guard_msgs in
#eval probe "test/fixtures/kk-empty-module/definition.kore"
