import KcoreSpec.ClosureMatch
import KcoreSpec.SchemaObligations
import KcoreSpec.TieParamLemma

/-! # The legacy tie at one input

The two searches have different domains. The sentence rows keep the identity of each written
axiom, even where no finite item matches. The forward rows cover every item checked by
`tieCheck`, including items obtained from conventions and families with several premises.
A direction on a lemma specifies the proof requested of its caller.
-/

set_option autoImplicit false

namespace KCore.LegacyTie

open ML Faithful KoreAML TieCheck

/-- A direct comparison of a written translation with one finite premise of Γ. -/
inductive Comparison where
  | identical | renamed | fromSentence | fromItem
  deriving DecidableEq, Repr

def Comparison.direction : Comparison → TieDir
  | .identical | .renamed => .equal
  | .fromSentence => .weaker
  | .fromItem => .entailed

def Comparison.check (how : Comparison) (sentence item : Item) : Bool :=
  match how with
  | .identical => decide (sentence.pat = item.pat)
  | .renamed => Rename.renEqB sentence.pat item.pat
  | .fromSentence => Rename.renLeB sentence.pat item.pat
  | .fromItem => Rename.renLeB item.pat sentence.pat

/-- The first matching item in this pass, with the source and target in their original order. -/
def pairedItem? (how : Comparison) (pool : List Item) (sentence : Item) : Option Item :=
  pool.find? (how.check sentence)

/-- The meaning of a successful comparison, in each interpretation. -/
theorem pairedItem_sound {how : Comparison} {pool : List Item} {sentence item : Item}
    (h : pairedItem? how pool sentence = some item) {M : Type} {I : Interpretation KoreAML.Sym M} :
    match how with
    | .identical | .renamed => (I ⊧ᴵ sentence.pat) ↔ (I ⊧ᴵ item.pat)
    | .fromSentence => (I ⊧ᴵ sentence.pat) → (I ⊧ᴵ item.pat)
    | .fromItem => (I ⊧ᴵ item.pat) → (I ⊧ᴵ sentence.pat) := by
  have hc := List.find?_some h
  cases how with
  | identical => exact (of_decide_eq_true hc) ▸ Iff.rfl
  | renamed => exact Rename.renEqB_sat hc
  | fromSentence | fromItem => exact Rename.renLeB_sat hc

/-- The four lists of finite premises used for direct sentence pairings in Γ. -/
def sentenceItems (c : Semantics) : List Item :=
  fnItems c ++ ruleItems c ++ consItemsK c ++ sigItems c

/-- Γ entails a sentence paired with an identical premise in the report's first pass. -/
theorem entailed_of_identical {c : Semantics} {sentence : Item}
    (h : (pairedItem? .identical (sentenceItems c) sentence).isSome) :
    Γ c ⊧ sentence.pat := by
  obtain ⟨it, hit⟩ := Option.isSome_iff_exists.mp h
  intro M _ I hI
  apply (pairedItem_sound (I := I) hit).mpr
  have hm := List.mem_of_find?_eq_some hit
  simp only [sentenceItems, List.mem_append] at hm
  rcases hm with ((hf | hr) | hc) | hs
  · exact sat_fns hI (.inl ⟨it, hf, rfl⟩)
  · exact sat_rules hI (.inl ⟨it, hr, rfl⟩)
  · exact sat_cons hI (.inl ⟨it, hc, rfl⟩)
  · exact sat_sig hI (.inl (.inl ⟨it, hs, rfl⟩))

/-- A requested lemma direction. All parameter lemmas in a report share a single witness. -/
inductive LemmaKind where
  | user | atValues | parameter
  deriving Repr, DecidableEq

def LemmaKind.direction : LemmaKind → TieDir
  | .user => .entailed
  | .atValues => .atValues
  | .parameter => .hypothesis

/-- The user's assertion at H, translated with this definition's declarations and aliases. -/
def LemmaKind.At (kind : LemmaKind) (k : Kore.Definition) (c : Semantics)
    (ad : AxiomDecl) (H : HookParams) : Prop :=
  let φ := (trAxiom k.symbolDecls k.aliasNames ad).pat
  match kind with
  | .user => Γ (c.withHooks H) ⊧ φ
  | .atValues | .parameter => EntailsAtValues (c.withHooks H) ad φ

/-- The legacy row author's choices for carried lemmas, by 1-based axiom index. -/
structure LemmaChoices where
  readsH : List Nat := []
  atValues : List Nat := []

/-- The reader's lemma shapes. A lemma named as reading H must pass the account's head check. -/
def lemmaKind? (c : Semantics) (scan : Parse.Scan) (domains : List Kore.Sentence)
    (cl : Parse.SentenceClass) (ad : AxiomDecl) (choices : LemmaChoices) : Option LemmaKind :=
  let s := Kore.Sentence.axiom ad.ax
  let registry := !Parse.isLibrarySentence s && (Parse.rawEqn? ad.ax).any (Parse.regLemmaEqn scan ·)
  if isParamLemma c cl s || isLibParamLemma c cl s ||
      (registry && appliesNoImplParam c ad.ax.pattern) then some .parameter
  else if cl == .inert .simplification && Parse.carriedIn [] (!scan.simpArg.isEmpty) domains s then
    if choices.readsH.contains ad.index && appliesHRead c ad.ax.pattern then some .parameter
    else if choices.atValues.contains ad.index then some .atValues else some .user
  else if registry then some .atValues
  else none

/-- Both sides of a direct pairing, or the source declaration alone when uncovered. -/
structure SentenceRow where
  declaration : AxiomDecl
  translation : Item
  pairing : Option (Comparison × Item)

/-- All written axioms, in order. Exact matches precede renamings and one-way comparisons.
The search considers finite signature, constructor, function and rule premises of Γ. -/
def sentenceRows (k : Kore.Definition) (c : Semantics) : List SentenceRow :=
  let pool := sentenceItems c
  let decls := k.symbolDecls
  let aliases := k.aliasNames
  k.axiomDecls.map fun ad =>
    let t := trAxiom decls aliases ad
    let pair := [Comparison.identical, .renamed, .fromSentence, .fromItem].findSome? fun how =>
      (pairedItem? how pool t).map (how, ·)
    ⟨ad, t, pair⟩

/-- Every lemma obligation of the user module, whether paired or uncovered.
This inventory can be computed independently of the item search. -/
def lemmaGoals (k : Kore.Definition) (c : Semantics) (choices : LemmaChoices := {}) :
    List (LemmaKind × AxiomDecl) := Id.run do
  let some m := k.modules.getLast? | return []
  let scan := Parse.scan m.sentences
  let domains := m.sentences.filterMap fun s => match s with
    | .axiom a => if (Parse.projectionDomain? a).isSome then some (Parse.bare s) else none
    | _ => none
  let names := Parse.namesOf k
  return k.axiomDecls.filterMap fun ad => do
    guard (ad.module == m.name.ident.name)
    let kind ← lemmaKind? c scan domains (Parse.classifyAxiom names ad.ax) ad choices
    return (kind, ad)

def lemmaDeclarations (goals : List (LemmaKind × AxiomDecl)) (kind : LemmaKind) : List AxiomDecl :=
  goals.filterMap fun (which, ad) => if which == kind then some ad else none

/-- Per-sentence user obligations quantify over every H. Parameter lemmas instead require
one H satisfying the function hypothesis and every such lemma simultaneously. -/
def LemmasHold (rows : List (LemmaKind × AxiomDecl)) (k : Kore.Definition) (c : Semantics) : Prop :=
  (∀ H, ∀ ad ∈ lemmaDeclarations rows .user, LemmaKind.user.At k c ad H) ∧
  (∀ H, ∀ ad ∈ lemmaDeclarations rows .atValues, LemmaKind.atValues.At k c ad H) ∧
  (lemmaDeclarations rows .parameter ≠ [] → ∃ H, FnHyp (c.withHooks H) ∧
    ∀ ad ∈ lemmaDeclarations rows .parameter, LemmaKind.parameter.At k c ad H)

/-- One counterinterpretation of a listed user lemma refutes the reported lemma obligations. -/
theorem not_lemmasHold_of_countermodel {goals} {k : Kore.Definition} {c : Semantics} {ad H}
    (had : ad ∈ lemmaDeclarations goals .user) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hΓ : I ⊧ᴵP Γ (c.withHooks H)) (hfalse : ¬ (I ⊧ᴵ (trAxiom k.symbolDecls k.aliasNames ad).pat)) :
    ¬ LemmasHold goals k c := fun h => hfalse (h.1 H ad had hΓ)

/-- The reason a forward item passes or fails, including the source group and proof family. -/
structure ForwardRow where
  part : String
  item : Item
  owned : Bool
  witness : Option (String × Checker)

def ForwardRow.passes (row : ForwardRow) : Bool := !row.owned || row.witness.isSome

/-- Forward coverage, semantic goals, and the precise rule and clause locations of the open
condition obligations within `FnHyp`. The three model goals concern distinct claims. -/
structure Report where
  sentences : List SentenceRow
  lemmas : List (LemmaKind × AxiomDecl)
  forward : List ForwardRow
  conflict : Option NoModelCheck.ConflictScope
  detached : Bool
  schemas : List SchemaGoal
  ruleConditions : List (Nat × List Nat)
  clauseConditions : List (Nat × Nat × List Nat)
  coreOK : Bool
  stepHypothesis : Prop
  executorModel : Prop
  textModel : Prop

/-- Acceptance reconstructed from the reported reasons. -/
def Report.accepted (r : Report) : Bool :=
  r.conflict.isNone && r.detached && r.forward.all ForwardRow.passes

/-- The failed conjuncts of the finite check. An uncertified own item keeps its part and pattern. -/
inductive Refusal where
  | conflict (scope : NoModelCheck.ConflictScope)
  | detachment
  | uncertified (part : String) (item : Item)

def Report.refusals (r : Report) : List Refusal :=
  (r.conflict.map Refusal.conflict).toList ++
    (if r.detached then [] else [.detachment]) ++
    (r.forward.filterMap fun row =>
      if row.passes then none else some (.uncertified row.part row.item))

/-- Report for any input to the legacy checker, even when the text and supplied semantics differ. -/
def report (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (Hs : List Spec.HookReadingId)
    (k : Kore.Definition) (c : Semantics) (choices : LemmaChoices := {}) : Report :=
  let idx := index (kgroups (groups Rs Cs k))
  let ctors := consIndex c
  let row := fun part (item : Item) w => ForwardRow.mk part item (own k c item.pat) w
  let forward := (partsSound c).flatMap fun (part, its) =>
    its.map fun it => row part it (witnessItemIdx idx ctors k c it)
  { sentences := sentenceRows k c
    lemmas := lemmaGoals k c choices
    forward := forward ++ [row "closure" (stepClosureItem c) (closureWitnessIdx idx ctors Cs k c)]
    conflict := NoModelCheck.conflictScope? Rs Cs k
    detached := detachedB c (detSorts k) (detSyms k)
    schemas := schemaGoals k c
    ruleConditions := Parse.owedCondDecided c
    clauseConditions := Parse.owedClauseCondDecided c
    coreOK := c.coreOK
    stepHypothesis := FnHyp c
    executorModel := Consistent c
    textModel := ∃ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP theory Rs Cs Hs k }

/-- A report for a text alone also preserves the reader and account refusals. An account refusal
is a diagnostic beside the finite tie verdict. -/
def reportText (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (Hs : List Spec.HookReadingId)
    (k : Kore.Definition) (choices : LemmaChoices := {}) : Except Parse.Refusal (Report × List Parse.Refusal) :=
  match Parse.parse k with
  | .error r => .error r
  | .ok d => .ok (report Rs Cs Hs k d.sem choices, Parse.accountRefusals k d)

/-- For every input and every lemma annotation the report gives exactly the existing verdict. -/
theorem accepted_eq (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (Hs : List Spec.HookReadingId)
    (k : Kore.Definition) (c : Semantics) (choices : LemmaChoices) :
    (report Rs Cs Hs k c choices).accepted = tieCheck Rs Cs k c := by
  rw [tieCheck_eq_witness]
  simp only [Report.accepted, report, List.all_append, List.all_cons, List.all_nil,
    List.all_flatMap, List.all_map, Function.comp_def, ForwardRow.passes,
    Bool.and_true, Bool.and_assoc, witnessItem, closureWitness]

/-- At an accepted pair the reported schema goals suffice for the forward model implication. -/
theorem own_of_report {Rs Cs Hs k c choices}
    (ht : (report Rs Cs Hs k c choices).accepted = true)
    (hs : ∀ g ∈ (report Rs Cs Hs k c choices).schemas, g.Holds Rs Cs Hs k c) :
    ∀ (M : Type) [Inhabited M] (I : Interpretation KoreAML.Sym M),
      I ⊧ᴵP theory Rs Cs Hs k → I ⊧ᴵP Γown c (detNames k c) := by
  rw [accepted_eq] at ht
  obtain ⟨hv, hd, hf⟩ := schemas_of_goals hs
  exact own_of_tieCheck ht hv hd hf

end KCore.LegacyTie
