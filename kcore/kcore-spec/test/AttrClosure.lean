/-
  The closure of the reader's attribute check (DONE-0 C4 part 2;
  findings/work/decision-c4-attr-classes.md section 6). Run from the package root:
  `lake env lean test/AttrClosure.lean`.

  For each text below and each sentence of its user module, imports included, `madeUpKey{}()` (a
  name that is no attribute key of E2's rows, `Parse.AttrKeyE2`) is appended to the sentence's
  attribute list. The edited sentence must be classed `refused` by `Parse.classify`, or be an
  equation or a rewrite axiom that `Parse.parse` of the text, with that one sentence edited,
  refuses with a detail naming the attribute (the readers of a rule and of an equation check its
  attributes, `ruleAttrFault?`, `eqnAttrFault?`). A sentence of krust's library (a
  `krust-builtin://` source) is read as its place only, pattern and attributes alike
  (`Parse.scanBuiltin`), and is counted apart: the question there is not one of attributes.

  The texts are chosen by coverage, not by name: between them they hold a sentence of every
  constructor of `InertReason`, `UnreadReason` and `ReadingNote` that `classify` gives a sentence of
  a text of the tree, and read sentences of every kind of sentence. The two rewrite axioms with a
  vacuous left side (`InertReason.vacuousLeft`, `vacuousLeftAtBool`), which only kompiled fixture
  texts outside the tree hold (e3-ml-rule-lhs-bottom, e3-ml-rule-lhs-floor), are written out below
  as one KORE text, with a collection sort of a K installation's file under a name of its own (read
  as a user's, `ownBuiltinNamed`), which no text of the tree holds. The output prints, per text, the sentences tried and how each edit ended, then
  the constructors no sentence reached (each list `*All` is every constructor, `*_all` its proof),
  and every sentence that accepted the attribute: none. A text `parse` refuses unedited is marked so:
  its edited rules and equations are refused naming the attribute all the same, or are none.
  `ruleRightDefined`, `equationPriority`, `owiseAsPriority`, `owiseDisjunctNarrower`,
  `overloadFunction`, `tokKItem`, `existsBindsNothing` and `overloadConfusion` are the class of no
  sentence of any text of the tree (the stages after `classify` give them, or the account counts
  them), so no text here reaches them.
-/
import KcoreSpec.Account

set_option autoImplicit false

open KCore KCore.Parse

namespace KCore.AttrClosure

/-- A name that is no attribute key of E2's rows. -/
def madeUp : Kore.AppPattern := KoreAML.attr "madeUpKey"

/-- The sentence with `a` appended to its attribute list. -/
def withAttr (a : Kore.AppPattern) : Kore.Sentence → Kore.Sentence
  | .import i => .import { i with attributes := i.attributes ++ [a] }
  | .sort s => .sort { s with attributes := s.attributes ++ [a] }
  | .hookedSort s => .hookedSort { s with attributes := s.attributes ++ [a] }
  | .symbol s => .symbol { s with attributes := s.attributes ++ [a] }
  | .hookedSymbol s => .hookedSymbol { s with attributes := s.attributes ++ [a] }
  | .alias s => .alias { s with attributes := s.attributes ++ [a] }
  | .axiom s => .axiom { s with attributes := s.attributes ++ [a] }
  | .claim s => .claim { s with attributes := s.attributes ++ [a] }

/-- The kind of a sentence. -/
def kindOf : Kore.Sentence → String
  | .import _ => "import" | .sort _ => "sort" | .hookedSort _ => "hooked-sort"
  | .symbol _ => "symbol" | .hookedSymbol _ => "hooked-symbol" | .alias _ => "alias"
  | .axiom _ => "axiom" | .claim _ => "claim"

def inertAll : List InertReason :=
  [.import, .claim, .simplification, .distinctCtors, .injectivity, .noJunk, .collectionLaw,
    .parametricFunctional, .vacuousLeft, .vacuousLeftAtBool]
theorem inert_all (r : InertReason) : r ∈ inertAll := by cases r <;> decide

def unreadAll : List UnreadReason :=
  [.cellCollectionInjection, .macroUnused, .parametricUnused, .setIdempotence, .overloadConfusion,
    .noSortPredicate]
theorem unread_all (r : UnreadReason) : r ∈ unreadAll := by cases r <;> decide

def noteAll : List ReadingNote :=
  [.reflectionAsOwn, .streamRule, .ruleRightDefined, .projectionDomainAsClause, .orSplit, .topAsVariable,
    .existsAsVariable, .andAsEnsures, .andTermsWeaker, .andTermsCut, .bottomAsEnsures, .orBottom,
    .orAsCases, .existsAsCases, .predicateAtBool, .andAtBool, .requiresOrSplit, .setVarInDropped,
    .keyFunctionAsMember, .equationPriority, .owiseAsPriority, .owiseDisjunctNarrower, .identityAlias,
    .existsRenamedApart, .existsDropped, .overloadFunction, .tokKItem, .notAsCondition, .andUnderAppCut,
    .connectiveCut, .lhsAndCut, .existentialClause, .existsBindsNothing]
theorem note_all (r : ReadingNote) : r ∈ noteAll := by cases r <;> decide

/-- The texts, paths relative to the package root. -/
def texts : List String := [
  "examples/ref-kimp/RefKimp/definition.kore",
  "examples/ref-kimp/claims/imp-sum-spec/spec.kore",
  "f2-examples/mlempty.kompile.kore",
  "prelude/f1-none.kore",
  "test/constructs/fixtures/hw-ex-unused-empty/hw-ex-unused-empty.kore",
  "f2-examples/c3-macro-rule-expanded.kompile.kore",
  "f2-examples/e3-ml-rule-rhs-and-var.kompile.kore",
  "f2-examples/e3-setvar-nonlinear.kompile.kore",
  "f2-examples/e3-ml-rule-lhs-and-pats.kompile.kore",
  "f2-examples/e3-ml-rule-lhs-implies.kompile.kore",
  "f2-examples/e3-ml-rule-lhs-top.kompile.kore",
  "f2-examples/parsym-app.kompile.kore",
  "f2-examples/e3-eq-exists-argname-ml.kompile.kore",
  "f2-examples/e3-eq-exists-bool-ml.kompile.kore",
  "f2-examples/mlreqv.kompile.kore",
  "f2-examples/e3-ml-eq-rhs-or-bottom.kompile.kore",
  "f2-examples/e3-ml-eq-rhs-and-pred.kompile.kore",
  "f2-examples/mleqbot.kompile.kore",
  "f2-examples/mleqort.kompile.kore",
  "test/constructs/fixtures/hw-allpath-alias/hw-allpath-alias.kore",
  "f2-examples/e3-ml-req-or-unheld.kompile.kore",
  "f2-examples/mlreqandapp.kompile.kore",
  "f2-examples/mlreqnot.kompile.kore",
  "f2-examples/e3-ml-req-bottom.kompile.kore",
  "f2-examples/e3-ml-rule-rhs-and-fn.kompile.kore",
  "f2-examples/mapkeyfn.kompile.kore",
  "test/constructs/fixtures/hw-ispred-mint/hw-ispred-mint.kore",
  "test/constructs/fixtures/hw-ex-shadow/hw-ex-shadow.kore",
  "f2-examples/rdr-cell-star-sibling.kompile.kore",
  "f2-examples/iot-cfg.kompile.kore"]

/-- The rewrite axioms of e3-ml-rule-lhs-bottom (`c(⊥)` on the left side) and e3-ml-rule-lhs-floor
(`\floor{Bool,Bool}(x)` on the left side), the only sentences of the fixtures' texts classed
`vacuousLeft` and `vacuousLeftAtBool`, and a hooked collection sort whose source is a K
installation's `domains.md` and whose name no library text declares, as a KORE text of one module
(`classify` reads neither names nor declarations for them). -/
def synthText : String := "[]
module SYNTH
  hooked-sort SortOwnMap{} [concat{}(Lbl'Unds'OwnMap'Unds'{}()), element{}(LblOwnMapItem{}()), hook{}(\"MAP.Map\"), org'Stop'kframework'Stop'attributes'Stop'Source{}(\"Source(/k/include/kframework/builtin/domains.md)\"), unit{}(Lbl'Stop'OwnMap{}())]
  axiom{} \\rewrites{SortGeneratedTopCell{}} (
      \\and{SortGeneratedTopCell{}} (
        Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(Lblc{}(\\bottom{SortExp{}}())),Var'Unds'DotVar1:SortK{})),Var'Unds'DotVar0:SortGeneratedCounterCell{}),
        \\top{SortGeneratedTopCell{}}()),
      \\and{SortGeneratedTopCell{}} (
      Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(Lbla{}()),Var'Unds'DotVar1:SortK{})),Var'Unds'DotVar0:SortGeneratedCounterCell{}), \\top{SortGeneratedTopCell{}}()))
  [UNIQUE'Unds'ID{}(\"71e098758e9f6a0e2e918f9f6bceccc1063cbd6a4af0540aa3fc810d7fa6e3fd\"), org'Stop'kframework'Stop'attributes'Stop'Location{}(\"Location(3,8,3,38)\"), org'Stop'kframework'Stop'attributes'Stop'Source{}(\"Source(e3-ml-rule-lhs-bottom.k)\")]
  axiom{} \\rewrites{SortGeneratedTopCell{}} (
      \\and{SortGeneratedTopCell{}} (
        Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(Lblb{}(\\floor{SortBool{}, SortBool{}}(Var'Unds'Gen0:SortBool{}))),Var'Unds'DotVar1:SortK{})),Var'Unds'DotVar0:SortGeneratedCounterCell{}),
        \\top{SortGeneratedTopCell{}}()),
      \\and{SortGeneratedTopCell{}} (
      Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(Lbldone{}()),Var'Unds'DotVar1:SortK{})),Var'Unds'DotVar0:SortGeneratedCounterCell{}), \\top{SortGeneratedTopCell{}}()))
  [UNIQUE'Unds'ID{}(\"57a96a3c82cdf8a73b4ecf80a0ff63f2b00e6672487039b71abb377b83a46b00\"), label{}(\"E3-ML-RULE-LHS-FLOOR.floor-bool-lhs\"), org'Stop'kframework'Stop'attributes'Stop'Location{}(\"Location(5,26,5,64)\"), org'Stop'kframework'Stop'attributes'Stop'Source{}(\"Source(e3-ml-rule-lhs-floor.k)\")]
endmodule []
"

/-- How the edit of one sentence ended. -/
inductive Outcome where
  | classRefused | parseRefused | library | accepted (why : String)

/-- The edit of sentence `i` of the user module `m` of `k`, its names `N`: the outcome. `full`:
whether `k` is a definition `parse` reads (a whole text); `synthText` is not. -/
def tryAt (k : Kore.Definition) (m : Kore.Module) (N : Names) (full : Bool) (i : Nat)
    (s : Kore.Sentence) : Outcome :=
  if isBuiltinSource (sentenceAttrs s) then .library else
  let s' := withAttr madeUp s
  match classify N s' with
  | .refused _ => .classRefused
  | c =>
    if full && ((scanRewrite s').isSome || (scanEqn s').isSome) then
      let m' := { m with sentences := m.sentences.set i s' }
      let k' := { k with modules := k.modules.dropLast ++ [m'] }
      match parse k' with
      | .error r => if (r.detail.splitOn "madeUpKey").length > 1 then .parseRefused
        else .accepted s!"{c.name}; parse refuses for another reason: {r.reason.name} {r.detail.take 80}"
      | .ok _ => .accepted s!"{c.name}; parse reads it"
    else .accepted c.name

/-- Per text: its line, the classes its sentences reached before the edit (with each sentence's
kind), and the sentences that accepted the attribute. -/
def runText (path : String) (src : String) (full : Bool) :
    IO (String × List String × List String) := do
  match Kore.parseDefinition src with
  | .error e => return (s!"{path}: KORE read error {e}", [], [])
  | .ok k =>
    let some m := k.modules.getLast? | return (s!"{path}: no module", [], [])
    let N := namesOf k
    let mut reached : List String := []
    let mut bad : List String := []
    let mut n := (0, 0, 0)
    for (s, i) in m.sentences.zipIdx do
      let c := classify N s
      reached := (s!"{kindOf s}: {c.name}") :: reached
      match tryAt k m N full i s with
      | .classRefused => n := (n.1 + 1, n.2.1, n.2.2)
      | .parseRefused => n := (n.1, n.2.1 + 1, n.2.2)
      | .library => n := (n.1, n.2.1, n.2.2 + 1)
      | .accepted w => bad := s!"{path} sentence {i} ({kindOf s}, {c.name}): {w}" :: bad
    let unedited := if !full then "" else match parse k with
      | .ok _ => "" | .error r => s!" (the text unedited is refused: {r.reason.name})"
    return (s!"{path}: {m.sentences.length} sentences: classify refuses {n.1}, parse refuses {n.2.1}, krust's library {n.2.2}, accepted {bad.length}{unedited}",
      reached.eraseDups, bad.reverse)

end KCore.AttrClosure

/--
info: examples/ref-kimp/RefKimp/definition.kore: 1104 sentences: classify refuses 1025, parse refuses 79, krust's library 0, accepted 0
examples/ref-kimp/claims/imp-sum-spec/spec.kore: 3 sentences: classify refuses 3, parse refuses 0, krust's library 0, accepted 0 (the text unedited is refused: preludeDiffers)
f2-examples/mlempty.kompile.kore: 266 sentences: classify refuses 264, parse refuses 2, krust's library 0, accepted 0 (the text unedited is refused: unheldVariable)
prelude/f1-none.kore: 162 sentences: classify refuses 111, parse refuses 0, krust's library 51, accepted 0 (the text unedited is refused: configuration)
test/constructs/fixtures/hw-ex-unused-empty/hw-ex-unused-empty.kore: 324 sentences: classify refuses 320, parse refuses 4, krust's library 0, accepted 0
f2-examples/c3-macro-rule-expanded.kompile.kore: 244 sentences: classify refuses 243, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-ml-rule-rhs-and-var.kompile.kore: 245 sentences: classify refuses 244, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-setvar-nonlinear.kompile.kore: 245 sentences: classify refuses 244, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-ml-rule-lhs-and-pats.kompile.kore: 251 sentences: classify refuses 250, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-ml-rule-lhs-implies.kompile.kore: 251 sentences: classify refuses 250, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-ml-rule-lhs-top.kompile.kore: 251 sentences: classify refuses 250, parse refuses 1, krust's library 0, accepted 0
f2-examples/parsym-app.kompile.kore: 275 sentences: classify refuses 274, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-eq-exists-argname-ml.kompile.kore: 279 sentences: classify refuses 278, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-eq-exists-bool-ml.kompile.kore: 280 sentences: classify refuses 279, parse refuses 1, krust's library 0, accepted 0
f2-examples/mlreqv.kompile.kore: 293 sentences: classify refuses 292, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-ml-eq-rhs-or-bottom.kompile.kore: 388 sentences: classify refuses 387, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-ml-eq-rhs-and-pred.kompile.kore: 388 sentences: classify refuses 387, parse refuses 1, krust's library 0, accepted 0
f2-examples/mleqbot.kompile.kore: 389 sentences: classify refuses 387, parse refuses 2, krust's library 0, accepted 0
f2-examples/mleqort.kompile.kore: 395 sentences: classify refuses 392, parse refuses 3, krust's library 0, accepted 0
test/constructs/fixtures/hw-allpath-alias/hw-allpath-alias.kore: 401 sentences: classify refuses 400, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-ml-req-or-unheld.kompile.kore: 402 sentences: classify refuses 401, parse refuses 1, krust's library 0, accepted 0
f2-examples/mlreqandapp.kompile.kore: 405 sentences: classify refuses 403, parse refuses 2, krust's library 0, accepted 0
f2-examples/mlreqnot.kompile.kore: 406 sentences: classify refuses 405, parse refuses 1, krust's library 0, accepted 0
f2-examples/e3-ml-req-bottom.kompile.kore: 407 sentences: classify refuses 405, parse refuses 2, krust's library 0, accepted 0
f2-examples/e3-ml-rule-rhs-and-fn.kompile.kore: 411 sentences: classify refuses 408, parse refuses 3, krust's library 0, accepted 0
f2-examples/mapkeyfn.kompile.kore: 417 sentences: classify refuses 415, parse refuses 2, krust's library 0, accepted 0
test/constructs/fixtures/hw-ispred-mint/hw-ispred-mint.kore: 427 sentences: classify refuses 423, parse refuses 4, krust's library 0, accepted 0
test/constructs/fixtures/hw-ex-shadow/hw-ex-shadow.kore: 429 sentences: classify refuses 426, parse refuses 3, krust's library 0, accepted 0
f2-examples/rdr-cell-star-sibling.kompile.kore: 456 sentences: classify refuses 456, parse refuses 0, krust's library 0, accepted 0
f2-examples/iot-cfg.kompile.kore: 3273 sentences: classify refuses 3264, parse refuses 9, krust's library 0, accepted 0
synthText: 3 sentences: classify refuses 3, parse refuses 0, krust's library 0, accepted 0
constructors reached by no sentence: [unread overloadConfusion, read ruleRightDefined, read equationPriority, read owiseAsPriority, read owiseDisjunctNarrower, read overloadFunction, read tokKItem, read existsBindsNothing]
kinds read: [axiom, hooked-symbol, symbol, hooked-sort, sort]
accepted: 0
-/
#guard_msgs in
open KCore.AttrClosure in
#eval show IO Unit from do
  let mut reached : List String := []
  let mut bad : List String := []
  for p in texts do
    let (line, r, b) ← runText p (← IO.FS.readFile p) true
    IO.println line
    reached := reached ++ r; bad := bad ++ b
  let (line, r, b) ← runText "synthText" synthText false
  IO.println line
  reached := reached ++ r; bad := bad ++ b
  let cls := reached.map fun x => ((x.splitOn ": ").drop 1).head!
  let missing := (inertAll.map (s!"inert {·.name}")) ++ (unreadAll.map (s!"unread {·.name}")) ++
    (noteAll.map (s!"read {·.name}")) |>.filter (!cls.contains ·)
  IO.println s!"constructors reached by no sentence: {missing}"
  IO.println s!"kinds read: {(reached.filter (·.endsWith ": read")).map (·.splitOn ": " |>.head!) |>.eraseDups}"
  IO.println s!"accepted: {bad.length}"
  for x in bad do IO.println x

/-! The hand-written fixtures of the decision's section 6: `parse`'s refusal of each, its reason and
the first 40 characters of its detail, which name the attribute. Their
account.txt prints the class line (`1 refused attrOutsideE2 [user]`) without the detail. -/

/--
info: hw-simp-owise: sentence 364 (Lblhalf): attrOutsideE2 (owise: no K text is written to a sentenc…)
hw-simp-priority: sentence 364 (Lblhalf): attrOutsideE2 (priority: no K text is written to a sent…)
hw-simp-anywhere: sentence 350 (Lblf): attrOutsideE2 (anywhere: no K text is written to a sent…)
hw-simp-owise-clause: sentence 349 (Lblf): attrOutsideE2 (owise: no K text is written to a sentenc…)
hw-simp-attr-unkeyed: sentence 350 (Lblf): attrOutsideE2 (madeUpKey: the name is no attribute key …)
hw-simp-subsort: sentence 164 (inj): attrOutsideE2 (subsort: the name is no attribute key of…)
hw-simp-overload: sentence 279 (LblsumEE): attrOutsideE2 (symbol-overload: the key states a proper…)
hw-ctor-axiom-attr: sentence 191 (Lbl'Hash'freezerneg0'Unds'): attrOutsideE2 (madeUpKey: beside constructor, the key o…)
hw-law-attr: sentence 401 (Lbl'Unds'LtCellList'Unds'): attrOutsideE2 (madeUpKey: beside unit, the key of a gen…)
hw-hooked-sort-attr: sentence 22 (SortMySet): sortAttribute (SortMySet: madeUpKey…)
hw-macro-attr: sentence 122 (Lblm1): symbolAttrUnkeyed (Lblm1: madeUpKey: the name is no attribu…)
hw-parametric-attr: sentence 142 (Lblsel): symbolAttrUnkeyed (Lblsel: madeUpKey: the name is no attrib…)
hw-import-attr: sentence 15 (K): attrOutsideE2 (madeUpKey: an attribute of an import, wh…)
-/
#guard_msgs in
#eval show IO Unit from do
  for n in ["hw-simp-owise", "hw-simp-priority", "hw-simp-anywhere", "hw-simp-owise-clause",
      "hw-simp-attr-unkeyed", "hw-simp-subsort", "hw-simp-overload", "hw-ctor-axiom-attr", "hw-law-attr",
      "hw-hooked-sort-attr", "hw-macro-attr", "hw-parametric-attr", "hw-import-attr"] do
    match Kore.parseDefinition (← IO.FS.readFile s!"test/constructs/fixtures/{n}/{n}.kore") with
    | .error e => IO.println s!"{n}: KORE read error {e}"
    | .ok k => match KCore.Parse.parse k with
      | .ok _ => IO.println s!"{n}: parse: ok"
      | .error r =>
        let place := match r.index with | some i => s!"sentence {i}" | none => "the module"
        IO.println s!"{n}: {place} ({r.head}): {r.reason.name} ({r.detail.take 40}…)"
