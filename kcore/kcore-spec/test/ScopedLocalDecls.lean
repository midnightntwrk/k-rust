import KcoreSpec.ScopedExecution
import KcoreSpec.Kore.Import

/-! The native fixtures through the public reader, with their own declaration numbers. -/

namespace ScopedLocalDeclsTest
open KCore KCore.Parse KoreAML

kore_definition c29 from "../../krs/semantics/kore/native/controls/c29-h0-int-add/c29-h0-int-add.kore"
kore_definition c80 from "../../krs/semantics/kore/native/controls/c80-h1-unhooked-sortint/c80-h1-unhooked-sortint.kore"
kore_definition t413 from "../../krs/semantics/kore/texts/t413-inj-no-subsort-pair/t413-inj-no-subsort-pair.kore"

private def accepts (k : Kore.Definition) (check : DeclarationRead (selectedText k 0) → Bool) : Bool :=
  match readDefinition k with
  | .ok (.declarations d) => check d
  | _ => false

private def localInt (s : Srt) (x : Int) := GroundTerm.dv s (.int x)

-- The operands acquire local sort numbers through the sort hook. Dispatch at the own
-- plus number returns that same local sort; the reserved INT.add number has no declaration.
example : accepts c29 (fun d =>
    let t := selectedText c29 0
    let s := nRegSorts + 1
    let f := nRegSyms + 2 + 2
    let r := ReadResult.declarations (k := c29) d
    let args := [localInt s 7, localInt s 35]
    d.names.sort? "SortN" == some s && d.names.symbol? "Lblplus" == some f &&
    d.names.intCarriers t == [s] &&
    d.readValue? [] (.dv (srt "N") "+007") == some (localInt s 7, s) &&
    d.lookupFn? f == some ⟨f, [s, s], s⟩ &&
    r.hookRes? f args == some (some (localInt s 42)) &&
    (r.hookRes? intAdd args).isNone && (r.hookRes? f [int 7, int 35]).isNone &&
    (Spec.keptAxioms t).map (·.index) == [1, 2, 3] && (declarationRuleItems t).length == 1 &&
    d.items.length == (Theory.ofDefinition t).signature.length + 4 && !d.tieCheck) = true := by decide +kernel

-- A different spelling for the same integer is warranted by the selected sort sentence.
example (d : DeclarationRead (selectedText c29 0)) :
    d.valuePremises [] (Spec.readingItem (selectedText c29 0) "kk:t405-hook-attribute"
      (Spec.dvSameAx (srt "N") "+007" "7")).pat := by
  apply Or.inr ∘ Or.inr
  constructor
  · rw [d.names_eq]; decide +kernel
  · exact .inr ⟨srt "N", .head _, "+007", "7", 7, 7, by decide +kernel,
      by decide +kernel, .inr (.inr ⟨rfl, by decide, rfl⟩)⟩

example : accepts c80 (fun d =>
    let t := selectedText c80 0
    d.names.sort? "SortInt" == some nRegSorts && (Spec.intSorts t).isEmpty &&
    d.names.symbols.isEmpty && (d.readValue? [] (.dv (srt "Int") "+007")).isNone &&
    (d.valueSort? [] (int 7)).isNone && (d.valueSort? [] (localInt nRegSorts 7)).isNone &&
    d.items.length == 6 && d.tieCheck) = true := by decide +kernel

-- Absence of every hook graph and literal premise, at every spelling.
example (d : DeclarationRead (selectedText c80 0)) (φ : P) : ¬ d.localDomain φ := by
  rintro ⟨_, graph | lit⟩
  · obtain ⟨_, decl, hd, _⟩ := graph
    have mem := DeclarationRead.declaration?_mem hd
    exact List.not_mem_nil (a := decl) mem
  · obtain ⟨S, mem, _⟩ := lit
    exact List.not_mem_nil (a := S) mem

-- Both declared instances are unary relations. Only the two written equations are added
-- to the signature. No subsort pair (including one to KItem) or triangle is supplied.
example : accepts t413 (fun d =>
    let t := selectedText t413 0
    let f := nRegSyms + 2
    let a := nRegSorts
    let b := nRegSorts + 1
    d.names.symbol? "inj" == some f && d.injectionSig? f (srt "A") (srt "B") == some ⟨f, [a], b⟩ &&
    d.injectionSig? f (srt "A") (srt "A") == some ⟨f, [a], a⟩ &&
    (d.injectionSig? (f + 1) (srt "A") (srt "B")).isNone &&
    (Spec.subsortPairs t).isEmpty && (Spec.injAxioms t).isEmpty &&
    (Spec.keptAxioms t).length == 2 && decide (d.items.map (·.pat) =
      ((Theory.ofDefinition t).signature ++ t.axiomDecls.map (Spec.axiomItem t)).map (·.pat)) &&
    (d.valueSort? [] (.inj a b (.ctor (f + 1) []))).isNone && d.tieCheck) = true := by decide +kernel

-- Use the registry's actual INT.add spelling with a valid binary signature whose sort
-- has the registry spelling but no INT.Int hook. Attribute and arity alone do not suffice.
private def mismatch : Kore.Definition :=
  let add := regSymNames.getD intAdd ""
  let ss := [Kore.Sentence.sort ⟨⟨⟨"SortInt"⟩⟩, [], []⟩,
    symbolDecl add ["Int", "Int"] "Int" [attr "function", attrStr "hook" "INT.add"]]
  ⟨[], [⟨⟨⟨"BAD-HOOK"⟩⟩, ss, []⟩]⟩

private def mismatchRefusal : Option (Option Nat × RefusalReason) :=
  match readDefinition mismatch with
  | .error r => some (r.index, r.reason)
  | _ => none

example : mismatchRefusal = some (some 1, .localHookSignature) := by decide +kernel

end ScopedLocalDeclsTest
