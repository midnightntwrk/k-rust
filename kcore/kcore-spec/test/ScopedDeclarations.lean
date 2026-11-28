import KcoreSpec.Account
import KcoreSpec.ScopedInert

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
#guard refusedAt [sortDecl "SortInt"] 0 .registrySortName
#guard refusedAt [sortDecl "SortS", symbolDecl "dotk" [] "S" []] 1 .registrySymbolName
#guard refusedAt [sortDecl "SortS", symbolDecl "Lblf" [] "S" [attr "function"]] 1 .unaccounted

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
