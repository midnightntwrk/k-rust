import KcoreSpec.Account
import KcoreSpec.ScopedInert
import KcoreSpec.ScopedValues

/-! The public reader on empty-prefix texts, using the actual signature and AML premises. -/

namespace ScopedDeclarationsTest
open KCore KCore.Parse KoreAML

private def mod (name : String) (ss : List Kore.Sentence) : Kore.Module := ⟨⟨⟨name⟩⟩, ss, []⟩
private def singleton (ss : List Kore.Sentence) : Kore.Definition := ⟨[], [mod "MAIN" ss]⟩
private def sortDecl (name : String) : Kore.Sentence := .sort ⟨⟨⟨name⟩⟩, [], []⟩
private def sortOnly := singleton [sortDecl "SortS"]

-- The six AML items are the complete finite premise inventory. In particular no constructor,
-- cell, subsort, function clause or hook graph is present. Compare patterns, not their labels.
private def sortOnlyOK : Bool :=
  match readDefinition sortOnly with
  | .ok (.declarations d) =>
    let s : SortDecl := ⟨"SortS", [], false⟩
    let expected := [definednessItem, sortConstantItem s, nonemptyItem s, sortsItem [s],
      ceilArityItem, ceilDefItem]
    d.names.sorts == ["SortS"] && d.names.symbols.isEmpty &&
      d.names.sort? "SortS" == some nRegSorts && (d.names.sort? "SortKItem").isNone &&
      (d.signature? kseq).isNone && (d.signature? dotk).isNone &&
      (d.names.symbol? "append").isNone && decide (d.items.map (·.pat) = expected.map (·.pat))
  | _ => false

example : sortOnlyOK = true := by decide +kernel
example : (Parse.refusals sortOnly).isEmpty = true := by decide +kernel

-- Discharge the inertness theorem's hypothesis for every registered number on this read.
private theorem sortOnly_off (slot : RegisteredSlot) :
    (DeclarationNames.ofText (selectedText sortOnly 0)).active slot.head = false := by
  cases slot with
  | sort i => exact (by decide +kernel : ∀ i : Fin regSortNames.length,
      (DeclarationNames.ofText (selectedText sortOnly 0)).active (RegisteredSlot.sort i).head = false) i
  | symbol i => rfl

-- A symbol can use a sort declared later in the same scope. The two sort-predicate slots stay
-- reserved. The declared arity is the only premise about Lblf.
private def twoSorts := singleton [sortDecl "SortS", symbolDecl "Lblf" ["T", "S"] "T" [], sortDecl "SortT"]

#eval show IO Unit from do
  let .ok (.declarations d) := readDefinition twoSorts | throw (IO.userError "plain signature refused")
  let f := nRegSyms + 2
  let s := nRegSorts
  let t := nRegSorts + 1
  let ar := arityItem ⟨"Lblf", [], [srt "T", srt "S"], srt "T", false, []⟩
  let aboutF := d.items.filter fun it => (psyms it.pat).contains (.symbol "Lblf")
  unless d.names.symbol? "Lblf" == some f && d.signature? f == some ⟨f, [t, s], t⟩ &&
      (d.signature? (nRegSyms + 1)).isNone && (d.signature? (f + 1)).isNone &&
      decide (aboutF.map (·.pat) = [ar.pat]) do
    throw (IO.userError "unexpected numbering, signature or law for Lblf")

private def refusedAt (ss : List Kore.Sentence) (i : Nat) (reason : RefusalReason) : Bool :=
  match readDefinition (singleton ss) with
  | .error r => r.index == some i && r.reason == reason
  | _ => false

-- Validity precedes fragment diagnostics. A registered spelling supplies no missing declaration.
#guard refusedAt [sortDecl "SortS", symbolDecl "Lblf" ["K"] "S" []] 1 .undeclaredInScope
#guard refusedAt [sortDecl "SortS", sortDecl "SortS"] 1 .duplicateDeclaration
#guard refusedAt [sortDecl "SortS", symbolDecl "dotk" [] "S" []] 1 .registrySymbolName
#guard refusedAt [sortDecl "SortS", symbolDecl "Lblf" [] "S" [attrStr "function" "x"]] 1 .unaccounted
#guard refusedAt [sortDecl "SortS", symbolDecl "Lblf" ["S", "S"] "S" [attrStr "hook" "INT.add"]] 1 .localHookSignature

private def values := singleton [sortDecl "SortS", sortDecl "SortT",
  symbolDecl "Lblz" [] "S" [attr "constructor", attr "functional"],
  symbolDecl "Lbls" ["S"] "T" [attr "functional", attr "constructor"],
  symbolDecl "Lblbare" [] "S" [], symbolDecl "Lblctor" [] "S" [attr "constructor"],
  symbolDecl "Lblpartial" [] "S" [attr "function"], symbolDecl "Lblone" [] "S" [attr "functional"]]

#eval show IO Unit from do
  let .ok (.declarations d) := readDefinition values | throw (IO.userError "value declarations refused")
  let rs := [Spec.ReadingId.functionalAttr]
  let s := nRegSorts
  let z := nRegSyms + 2
  let r := ReadResult.declarations (k := values) d
  let zp := ap "Lblz" []
  let sp := ap "Lbls" [zp]
  let zv := GroundTerm.ctor z []
  let sv := GroundTerm.ctor (z+1) [zv]
  unless d.readValue? rs zp == some (zv, s) && d.readValue? rs sp == some (sv, s+1) &&
      r.valueSort? rs sv == some (s+1) && (d.readValue? [] zp).isNone &&
      (d.readValue? [.ctorNoConfusion] zp).isNone && (d.readValue? rs (ap "Lbls" [sp])).isNone &&
      (d.readValue? rs (ap "Lbls" [])).isNone do throw (IO.userError "constructor value membership")
  unless r.lookupCtor? (z+3) == some ⟨z+3, [], s⟩ && r.lookupFn? (z+4) == some ⟨z+4, [], s⟩ &&
      (r.lookupFn? z).isNone && (r.lookupFn? (z+5)).isNone && (r.lookupCtor? (z+2)).isNone &&
      ["Lblbare", "Lblctor", "Lblpartial", "Lblone", "Lblmissing", "dotk"].all
        (fun f => (d.readValue? rs (ap f [])).isNone) do throw (IO.userError "declaration roles")
  unless [dotk, kseq, intAdd, nRegSyms, z+6].all (fun f =>
      (r.lookupFn? f).isNone && (r.lookupCtor? f).isNone && (r.valueSort? rs (.ctor f [])).isNone) &&
      (r.valueSort? rs (int 0)).isNone && (r.valueSort? rs (.inj s Srt.kitem zv)).isNone &&
      (r.valueSort? rs (.list Srt.list [])).isNone do throw (IO.userError "inactive value form")
  unless (r.hookRes? intAdd [int 2, int 3]).isNone && (r.hookRes? (z+4) []).isNone do
    throw (IO.userError "hook dispatch without a selected binding")
  let text := selectedText values 0
  let [zero, succ, _, ctor, fn, one] := Spec.symDecls text | throw (IO.userError "declaration order")
  -- Only Lblz and Lblctor form a distinct pair. Lbls has another result sort.
  let nc := Spec.ReadingId.ctorNoConfusion
  let fnl := Spec.ReadingId.functionalAttr
  let expected := [zero, succ, ctor].map Spec.noConfusionSelf ++ [Spec.noConfusionPair zero ctor]
  let pats := fun (key : String) (axs : List Kore.Axiom) => axs.map fun ax => (Spec.readingItem text key ax).pat
  unless decide ((Spec.readings text nc).map (·.pat) = pats nc.key expected) &&
      decide ((Spec.readings text fnl).map (·.pat) = pats fnl.key ([zero, succ, one].map Spec.functionalAxiom)) &&
      decide ((Spec.functionBoundItems text).map (·.pat) =
        pats "kk:t244-eq-many-valued-no-functional" [Spec.functionBoundAxiom fn]) do
    throw (IO.userError "attribute premise inventory")

-- Exercise the same queries at the configured reader's public entry point.
#eval show IO Unit from do
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile "test/fixtures/kk-empty-module/definition.kore"))
  let .ok (.configured d) := readDefinition k | throw (IO.userError "configured read failed")
  let r := ReadResult.configured (k := k) d
  let dk := GroundTerm.ctor dotk []
  unless r.valueSort? [] dk == some Srt.k && r.valueSort? [] (int 0) == some Srt.int &&
      r.lookupCtor? kseq == some ⟨kseq, [Srt.kitem, Srt.k], Srt.k⟩ &&
      r.hookRes? intAdd [int 2, int 3] == some (some (int 5)) &&
      d.sem.allFns.all (fun fn => r.lookupFn? fn.label == some fn.sig) do
    throw (IO.userError "configured lookup or membership")

-- A different sentence order and a repeated axiom state the same prelude. Changing the
-- axiom body while retaining its attributes must still produce a content diagnostic.
#eval show IO Unit from do
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile "test/fixtures/kk-empty-module/definition.kore"))
  let some root := k.modules.getLast? | throw (IO.userError "missing user module")
  let reordered := k.modules.dropLast.map fun m =>
    let (imports, own) := m.sentences.partition Kore.Sentence.isImport
    let duplicate := own.find? fun | .axiom _ => true | _ => false
    { m with sentences := imports ++ own.reverse ++ duplicate.toList }
  let .ok _ := parse { k with modules := reordered ++ [root] }
    | throw (IO.userError "reordered prelude with repeated axiom refused")
  let changed := reordered.map fun m => { m with sentences := m.sentences.map fun
    | .axiom a => .axiom { a with pattern := .bottom (.var Spec.sortR) }
    | s => s }
  let bad := { k with modules := changed ++ [root] }
  if SamePrelude changed preludeModules then throw (IO.userError "different axiom body accepted")
  unless (preludeRefusal bad).index.isSome && (preludeRefusal bad).detail.contains "unexpected axiom" do
    throw (IO.userError "missing altered axiom diagnostic")

-- A second module stays on the configured route in this slice. Its declarations are absent
-- from the selected signature when the root does not import it.
private def sibling : Kore.Definition :=
  ⟨[], [mod "OTHER" [sortDecl "SortU"], mod "MAIN" [sortDecl "SortS"]]⟩
example : (DeclarationNames.ofText (selectedText sibling 1)).sorts = ["SortS"] := by decide +kernel
example : (readSingleton? sibling).isNone = true := by decide +kernel

-- Physical prefix equality alone cannot supply KSEQ or INJ to the configured reader.
#eval show IO Unit from do
  let k := { sortOnly with modules := preludeModules ++ sortOnly.modules }
  let .error r := readDefinition k | throw (IO.userError "unimported prelude accepted")
  unless r.reason == .preludeDiffers && r.detail.contains "KSEQ" && r.detail.contains "INJ" do
    throw (IO.userError s!"wrong out-of-scope diagnostic: {repr r}")

-- A configured finish failure still retains the contradiction detected from the full theory.
#eval show IO Unit from do
  let k ← IO.ofExcept (Kore.parseDefinition
    (← IO.FS.readFile "test/fixtures/kk-t306-eq-rhs-top-not/definition.kore"))
  let .error r := readDefinition k | throw (IO.userError "unbounded function result accepted")
  unless r.reason == .functionBoundConflict do throw (IO.userError s!"lost function bound: {repr r}")

end ScopedDeclarationsTest
