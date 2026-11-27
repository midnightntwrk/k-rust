import KcoreSpec.Account
import KcoreSpec.TieCheck

set_option autoImplicit false

namespace KCore.Reverse

open KoreAML

/-- An axiom's one-based ordinal in the translation and its zero-based position among all
KORE sentences (the numbering used by the KCore reader). -/
structure WrittenAt where
  module : String
  axiomIndex : Nat
  sentenceIndex : Nat
  deriving Repr

/-- Index the actual module sentences before filtering out declarations and claims. -/
def axiomLocations (k : Kore.Definition) : Array WrittenAt :=
  let sentences := k.modules.flatMap fun m => m.sentences.map (m.name.ident.name, ·)
  let axs := sentences.zipIdx.filterMap fun ((m, s), i) =>
    match s with
    | .axiom _ => some (m, i)
    | _ => none
  (axs.zipIdx.map fun ((m, i), j) => ⟨m, j + 1, i⟩).toArray

/-- Finite occurrences retain the actual generated axiom (including sort and symbol arguments)
or declaration label, plus the selected reading and written source when applicable. -/
structure Source where
  family : String
  generator : String
  reading : Option String := none
  written : Option WrittenAt := none
  declaration : Option String := none
  instanceAx : Option Kore.Axiom := none

structure Occurrence where
  origin : Source
  item : Item

private def writtenFamily (ax : Kore.Axiom) : String :=
  if Spec.hasAttr ax.attributes "subsort" then "subsort"
  else if Spec.hasAttr ax.attributes "functional" then "functionality"
  else if let some reason := Parse.ctorAxiomClass ax then reason.name
  else if Parse.isCollectionLaw ax then "algebraic law"
  else if Spec.hasAttr ax.attributes "symbol-overload" then "overload"
  else "written axiom"

/-- Step and equation generators carry the original one-based axiom ordinal, using zero only
for a generated closure. Other reading generators also use zero for synthesized axioms. -/
private def fromNumbered (locs : Array WrittenAt) (k : Kore.Definition) (family generator key : String)
    (reading : Option String) (p : Nat × Kore.Axiom) : Occurrence :=
  let written := if p.1 == 0 then none else locs[p.1 - 1]?
  let kind := if family == "step" then (if p.1 == 0 then "closure" else "rewrite") else family
  ⟨{ family := kind, generator, reading, written, instanceAx := some p.2 },
    Spec.axiomItem k ⟨p.1, key, p.2⟩⟩

private def readingRows (locs : Array WrittenAt) (k : Kore.Definition) (r : Spec.ReadingId) :
    List Occurrence :=
  match r with
  | .cellSetDedup =>
    (Spec.heldBack k r.key).map fun ad =>
      ⟨{ family := r.key, generator := "heldBack", reading := some r.key,
          written := locs[ad.index - 1]?, instanceAx := some ad.ax }, Spec.axiomItem k ad⟩
  | r => (Spec.readingAxioms k r).map fun ax =>
      ⟨{ family := r.key, generator := "readingAxioms", reading := some r.key,
          instanceAx := some ax }, Spec.readingItem k r.key ax⟩

private def conventionFamily : Spec.ConvReading → String
  | .appliedRuleBlocks | .undefinedRhsDoesNotBlock => "step"
  | .eqNonExecInOrder | .eqNonExecOutsideOrder => "equation"
  | c => c.key

private def conventions (locs : Array WrittenAt) (k : Kore.Definition) : List Occurrence :=
  let generated (family generator key : String) (ax : Kore.Axiom) : Occurrence :=
    ⟨{ family, generator, instanceAx := some ax }, Spec.readingItem k key ax⟩
  let labelled (family : String) (it : Item) : Occurrence :=
    ⟨{ family, generator := it.rule, declaration := some it.label }, it⟩
  (Spec.stepSpec k).map (fromNumbered locs k "step" "stepSpec" "kk:t02-step-successors" none) ++
  (Spec.eqSpec k).map (fromNumbered locs k "equation" "eqSpec" "kk:t12-eq-priority-owise" none) ++
  (Spec.injAxioms k).map (generated "injection" "injAxioms" "kk:t399-inj-coherence-convention/kk:t401-inj-ctor-distinct") ++
  (Spec.ctorApartAxioms k).map (generated "constructor-injection apartness" "ctorApartAxioms" "kk:t401-inj-ctor-distinct") ++
  (Spec.nextArityItems k).map (labelled "next arity") ++
  (Spec.domainAxioms k).map (fun (key, ax) => generated ("domain " ++ key) "domainAxioms" key ax) ++
  ((Spec.emptyMapSizeItems k).map fun it =>
    ⟨{ family := "empty map size", generator := "emptyMapSizeItems", declaration := some it.label }, it⟩) ++
  Spec.sortedStepItems.map (labelled "sorted step")

/-- Every finite list in the selected theory, in emission order within each list. Equal patterns
from different sources and repeated reading selections are separate occurrences. -/
def finiteIndex (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition) :
    List Occurrence :=
  let locs := axiomLocations k
  ((Theory.ofDefinition k).signature.map fun it =>
    ⟨{ family := it.rule, generator := "signature", declaration := some it.label }, it⟩) ++
  ((Spec.keptAxioms k).map fun ad =>
    ⟨{ family := writtenFamily ad.ax, generator := "keptAxioms", written := locs[ad.index - 1]?,
        instanceAx := some ad.ax }, Spec.axiomItem k ad⟩) ++
  conventions locs k ++
  (((Spec.symDecls k).filter Spec.hasFunctionBound).map fun d =>
    ⟨{ family := "function bound", generator := "functionBoundAxiom", declaration := some d.name },
      Spec.readingItem k "kk:t244-eq-many-valued-no-functional" (Spec.functionBoundAxiom d)⟩) ++
  ((Spec.liveReadings Rs).flatMap (readingRows locs k)) ++
  (Cs.flatMap fun c => (Spec.convReadingAxioms k c).map
    (fromNumbered locs k (conventionFamily c) "convReadingAxioms" c.key (some c.key)))

private theorem readingRows_items (locs : Array WrittenAt) (k : Kore.Definition) (r : Spec.ReadingId) :
    (readingRows locs k r).map Occurrence.item = Spec.readings k r := by
  cases r <;> simp [readingRows, Spec.readings, List.map_map, Function.comp_def]

/-- Projecting away origins recovers exactly the finite theory lists, with their multiplicities. -/
theorem finiteIndex_items (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition) :
    (finiteIndex Rs Cs k).map Occurrence.item =
      Spec.specSentences k ++ Spec.convSentences k ++ Spec.functionBoundItems k ++
      (Spec.liveReadings Rs).flatMap (Spec.readings k) ++ Cs.flatMap (Spec.convReadingItems k) := by
  simp [finiteIndex, Spec.specSentences, Spec.convSentences, Spec.functionBoundItems,
    Spec.domainSentences, conventions, fromNumbered, List.map_map,
    List.map_flatMap, Function.comp_def, readingRows_items, List.append_assoc]
  rfl

/-- The audit includes every dropped written declaration even when it has no replacement.
An indexed replacement can be joined by its written position. -/
def droppedIndex (k : Kore.Definition) : List (Option WrittenAt × String) :=
  let locs := axiomLocations k
  (Spec.droppedAxioms k).map fun (ad, why) => (locs[ad.index - 1]?, why)

end KCore.Reverse
