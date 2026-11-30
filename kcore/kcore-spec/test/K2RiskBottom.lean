import KcoreSpec.Kore.KoreTerm
import KcoreSpec.Parse
import KcoreSpec.TieCheck

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace KCore.BottomRisk

open ML KoreAML TieCheck

kore_term fixture from "test/fixtures/kk-t105-concrete-rule/definition.kore"

/-- The closed bottom pattern at the fixture's top-cell sort. -/
def bottomAx : Kore.Axiom := ⟨[], .bottom (srt "GeneratedTopCell"), []⟩

/-- Append one sentence to the last (main) module. -/
def appendBottom (k : Kore.Definition) : Kore.Definition :=
  { k with
    modules := k.modules.modify (k.modules.length - 1)
      (fun m => { m with sentences := m.sentences ++ [.axiom bottomAx] }) }

noncomputable abbrev modified := appendBottom fixture

/-- The reader's classifier refuses the added sentence. -/
theorem bottom_shape_refused :
    Parse.classify (Parse.namesOf modified) (.axiom bottomAx) = .refused .axiomShape := by
  generalize Parse.namesOf modified = N
  have noErratum : N.cellText.any (fun k => Spec.cellNoJunkErratum k bottomAx) = false := by
    cases N.cellText <;> rfl
  simp only [Parse.classify, Parse.classifyAxiom, noErratum, Bool.false_eq_true, ite_false]
  rfl

/-- The actual theory keeps the bottom sentence and declares its result sort nonempty.
`Kore/Translate.lean:137,282–283,311–326,344–349` translates bottom to sorted
negated top and equates it to the whole sort under the empty list of guards. -/
theorem bottom_noModel (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M) :
    ¬ (I ⊧ᴵP theory Rs Cs Hs modified) := by
  intro hI
  have hD := defOK_of (sat_definedness hI)
  have hd : modified.sortDecls.any (fun d => d.name == "SortGeneratedTopCell" && d.params.isEmpty) =
      true := by decide +kernel
  obtain ⟨⟨n, ps, b⟩, hd, hn⟩ := List.any_eq_true.mp hd
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hn
  obtain ⟨rfl, rfl⟩ := hn
  have hne : I ⊧ᴵ (nonemptyItem ⟨"SortGeneratedTopCell", [], b⟩).pat := by
    apply hI _ (.inl (specFull_of_mem (List.mem_append_left _ (List.mem_append_left _ ?_))))
    simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, hd, rfl⟩)))))
  obtain ⟨m, hm⟩ := nonempty_of hD hne (e := val0)
  have ha : modified.axiomDecls.any (fun ad => decide (ad.ax = bottomAx)) = true := by decide +kernel
  obtain ⟨⟨i, modName, ax⟩, ha, he⟩ := List.any_eq_true.mp ha
  obtain rfl : ax = bottomAx := of_decide_eq_true he
  have keep : Spec.dropOf? modified ⟨i, modName, bottomAx⟩ = none := by rfl
  have hb : I ⊧ᴵ (trAxiom modified.symbolDecls modified.aliasNames ⟨i, modName, bottomAx⟩).pat := by
    apply hI _ (.inl (specFull_of_mem (List.mem_append_left _ (List.mem_append_right _ ?_))))
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨ha, by simp [keep]⟩, rfl⟩
  have hbot := (trAxiom_at hD hb val0 (by intro v hv; contradiction) m).mpr hm
  exact (interp_sNot.mp hbot).1 ((interp_sTop hD (by rfl) m).mpr hm)

/-- `TieCount.defaultKeys` split with `specOf` and `convOf` (TieCount.lean:126–135). -/
private abbrev Rs : List Spec.ReadingId := [.ctorNoConfusion, .functionalAttr, .ctorsForSort, .tokenDistinctElements]
private abbrev Cs : List Spec.ConvReading := [.appliedRuleBlocks]

/-- The contradiction detector misses the kept bottom under the default readings. -/
theorem bottom_conflict_clear : NoModelCheck.conflictScope? Rs Cs modified = none := by decide +kernel

/-- The tiecount entry point needs a successful parse before calling the checker. -/
def readAndCheck (k : Kore.Definition) : Bool :=
  match Parse.parse k with
  | .ok d => tieCheck Rs Cs k d.sem
  | .error _ => false

theorem bottom_reader_tie_refused : readAndCheck modified = false := by
  let m := modified.modules.getLast!
  have last : modified.modules.getLast? = some m := by rfl
  have refuse : (Parse.RefusalReason.axiomShape, Parse.headOf (.axiom bottomAx)) ∈
      (Parse.scan m.sentences).refused := by
    apply List.mem_filterMap.mpr
    refine ⟨.axiom bottomAx, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    rfl
  cases hv : Kore.valid modified with
  | error => simp only [readAndCheck, Parse.parse, hv]
  | ok u =>
    cases u
    by_cases hp : Parse.SamePrelude modified.modules.dropLast preludeModules
    · cases h : (Parse.scan m.sentences).refused with
      | nil => rw [h] at refuse; contradiction
      | cons =>
        cases hs : Parse.prefixInScope modified <;>
          simp only [readAndCheck, Parse.parse, hv, last, hp, hs, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, h]
    · simp only [readAndCheck, Parse.parse, hv, last, hp, ↓reduceIte]

/- Check the control, the actual reader refusal and the raw check with the
control's semantics. `tieCheck` takes the text and semantics independently.
The raw Boolean is an executable assertion. Direct kernel reduction exceeded
the lane budget. Its keyed comparisons and constructor index use `String.hash`
(`TieCheck.lean:429–445,474–485,637–641`), opaque in Lean's `Init.Prelude`. -/
#eval show IO Unit from do
  let k ← IO.ofExcept (Kore.parseDefinition
    (← IO.FS.readFile "test/fixtures/kk-t105-concrete-rule/definition.kore"))
  let .ok d := Parse.parse k | throw (IO.userError "control refused by reader")
  unless tieCheck Rs Cs k d.sem do throw (IO.userError "control refused by tieCheck")
  let k' := appendBottom k
  let .error r := Parse.parse k' | throw (IO.userError "reader accepted bottom")
  unless r.reason == .axiomShape do throw (IO.userError s!"unexpected refusal: {repr r.reason}")
  unless tieCheck Rs Cs k' d.sem do throw (IO.userError "raw tieCheck refused bottom")

end KCore.BottomRisk
