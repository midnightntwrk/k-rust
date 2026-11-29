/-
  `lake exe tiecount [--readings=KEY,…] FILE…`: for each KORE text, one JSON line on what the forward
  tie's checker (`KCore.TieCheck.tieCheck`, KcoreSpec/TieCheck.lean) decides on it, part by part.

  - `read`: `ok`, `read-error` (the KORE does not parse) or `refused` (the reader refuses it). A
    refused text carries `refusals`: each refusal's reason (`RefusalReason.name`), kind
    (`RefusalReason.kind`: `no-meaning`, `open` or `unsupported`) and ticket (`RefusalReason.ticket`),
    as `kcore gen --refusals-json` prints them. A proved function-bound conflict also carries
    the specFull rejection. Its uncertified count is null because the reader produced no items.
  - `readings`: the finite readings `tieCheck` is run under, `Spec.lean`'s (`ReadingId`) and the
    conventions' (`ConvReading`). Default: `kk:t396-ctor-attribute-alone#no-confusion`, `kk:t397-functional-attribute-alone#functional-axiom`,
    `kk:t03-applied-rule-blocks#applied-blocks`, `kk:t396-ctor-attribute-alone#constructors-for-sort` (no placeholder, and one of the two t03
    alternatives), and `kk:t440-hookless-token-dv#distinct-elements`. `--readings=` with no key
    runs under none. TIECOUNT_READINGS supplies the same comma-separated selection to an indexed census.
  - `domain_readings`: the token reading needed by the domain premises and the SCHEMADOM fixed
    graph readings witnessed by a sorted, own equation, including at unwritten argument tuples.
  - `detachedB`: the detached names' check, at `detSorts`/`detSyms` (their counts in `detached`).
  - `sources`: the number of sentences of each source of `textSentences` (`TieCheck.groups`).
  - `parts`: for each finite part of `Γc c ∪ Γstep c` (`TieCheck.parts`): its items, those naming a
    detached name (not `Γown`'s, not checked), the own items certified, by checker (`renEq`,
    `renLe`: family 1; `consEntailed`: a constructor item whose premises family 1 certifies,
    `TieCheck.consEntailed`; `closureEntailed`: the closure's item at a text with no rule,
    `TieCheck.closureEntailed`, and `closureMatched`: at a text with rules, spec's closure at the
    top cell's sort matched to Γ's, `TieCheck.closureMatched`, the closure family) and by the source that certifies them (`by_source`: the first source,
    in the order of `sources`, with a sentence that certifies the item, so a reading is counted only
    where neither `spec` nor `conv` certifies it: the readings the item needs; for `consEntailed`
    the sources its premises read, joined by `+`), the own items still uncertified after classification, their count by rule
    (`uncertified_by_rule`), and up to 3 labels of those.
  - `bool_closed_conv`: where Bool is a literal sort of the semantics, whether the tie's checker
    certifies `boolClosed` from the conventions alone (`itemOK`'s family 1 or `consEntailed` over the
    one source `conv`, `Spec.convSentences k`); `null` elsewhere. Γcl states the item only where the
    semantics also reads a confined sort.
  - `closure_family`: the closure family at a text with rules: its `gates`
    (`ClosureEntail.gates`), whether no rule at the run's sort has a competitor (`closure_free`,
    `Spec.closureFree`), the match (`matched`, `TieCheck.closureMatched`), the numbers of rules of
    the text (`spec_rules`) and of the semantics (`rules`), and of distinct priorities among the
    latter (`priorities`).
  - `conditioned`: every constructor item proved only under the listed missing subsort sentences
    and their applicable injection conventions (kk:t241-kitem-nojunk-sort-left-out, kk:t423-unstated-fact-conditional-end). A written path suffices for
    the pair. The part counts these items separately from certified and uncertified items.
    `accepted_if_conditioned` reports whether the remaining finite checks pass.
  - `first_uncertified`: the first remaining uncertified item with its part, rule and label.
  - `sound`, `complete`: the two verdicts of the tie per part (lane L3c). `sound` is
    `TieCheck.tieCheckSound` (the parts but the closure, `partsSound`), computed from the witnesses
    (`tieCheckSound_eq_witness`); `complete` is `tieCheckComplete`, the sound part and the closure's
    item (`closurePass_eq_witness`). Each verdict counts the remaining uncertified items in its
    parts. A rejection identifies the failed gate, the first uncertified item, or the first
    conditioned item when only conditions remain. A complete reject whose sound part accepts
    is the closure's.
  - `accepted`: `tieCheck`, which is `complete` (`TieCheck.tieCheckComplete_eq`).
    For each successfully read text, `hypotheses` records the discharge status and check
    for each side condition of `own_of_tieCheck` and `specSound_tieCheck`.
    `hypotheses.FnDet.status` is `proved`, `refuted` or `open`. A refutation records a
    call and its two witnessed results. Only a proof sets `discharged` to true.
    `undischarged` names the outstanding side conditions and `guarantee` states the accepted model claim.
    `quantified` describes the carriers, interpretations and steps over which the claims hold.
    Its `freeParameterGraphs` list names the declarations whose own graphs must agree with the model's H.
    The summary on stderr counts accepted rows by `verdict` (unconditional or conditional).
    Rejected rows carry no guarantee. When reading failed there is no semantics to check.
  - `kitem_omitted`: `Semantics.kitemOmitted` (KcoreSpec/KItemWritten.lean), the sorts `Γ` holds
    below KItem with no written path into KItem: for each, the pair X < KItem is the reader's
    (`Parse.ReadingNote.tokKItem`), not the text's (kk:t241-kitem-nojunk-sort-left-out). Reported
    only: no verdict reads it. `kitem_omitted_text` is the same list computed from the text's own
    relation (`Spec.subsortRel`), and `kitem_nojunk_omitted` the sorts of `Parse.tokKItemOmitted`
    (the generators of KItem that a no-junk axiom of KItem read does not list).
  - `step_open`: `SpecConv.stepOpen`, the step sentences in neither spec nor a reading: a rule by its
    axiom index and why, or the closure at a sort. No entry comes from a sort with sort parameters:
    a declared one is a constructor whose instances each have their closure (`Spec.closureSchema`).
    `tieCheck` does not read this list: it asks the closure at the run's sort only (the top cell's,
    `Faithful.stepClosureItem`), so an entry at another sort is reported and blocks nothing.
    `step_open_run_sort` holds the entries at a rule or closure of the run's sort (`SortGeneratedTopCell`).
  - `unsupported` also lists `SpecConv.stepUnformed` (ticket `param-sort-closure`): the sentences of
    a rule with sort parameters, ruled instance by instance and not formed by KCore.
  - `eq_open`: `SpecConv.eqOpen`, the equation sentences in neither spec nor silent: an equation
    axiom by its index, why (its numbers, its form, or `non-executable`: kk:t214-eq-nonexec-owise's
    point) and the reading names it is open under.
  - `eq_restricted`: the indices of the equation axioms that are in spec with a restricted premise
    (kk:t12-eq-priority-owise `[ruling.kore]`), not as written.
  - `schemas`: the schema hypotheses `tieForwardOwn_of` takes. `SchemaDvArity` and `SchemaDomains`
    always have own premises. `SchemaFallback` is reported `empty` only when the semantics has no
    function and every interpreted hook is detached (then every fallback premise names a detached
    name); otherwise `applies`, an over-approximation.
  - `reverse`: counts and first uncovered origins per family for finite occurrences and
    parameterized generators. Generator counts require a proof for all emitted instances.
    Indices in each uncovered list refer to that report population in emission order.
    Dropped written axioms link to their finite replacement occurrences by KCore sentence index.
    The hook reading in `--readings` selects its reverse sources.
  - `ms`: wall time of the text, in milliseconds; `ms_read` of it the reading, `ms_tie` the tie.
-/
import KcoreSpec.Parse
import KcoreSpec.Account
import KcoreSpec.RefusalKind
import KcoreSpec.KItemWritten
import KcoreSpec.TieCheck
import KcoreSpec.ReverseSchema
import KcoreSpec.SchemaObligations
import KcoreSpec.ClausePredicateWitness
import KcoreSpec.FnObligations
import KcoreSpec.FnDetCheck
import KcoreSpec.FnResultConflict
import Lean.Data.Json

open Lean KCore KCore.TieCheck

namespace TieCount

/-- Every written subsort `a < b` (`Spec.subsortPairs`) that KCore's reader does not hold in
`c.subsorts`, with the ticket that is to add it, so that no written sentence goes missing silently.
- `L15`: `b` a collection sort, today a cell sort below its cell collection's sort (Parse's `eventOf`
  admits a cell sort below a user sort only, FaithOK's `genWf` a constructor sort above). KCore's Γ
  then misses `inj{a,b}` and states an apartness the text's triangle refutes; the tie refuses it.
- `subsort-drop`: any other, a finding to report (none in base or the KK corpus, 2026-11-24: 7 texts
  drop a subsort, all at a collection sort). -/
def droppedSubsorts (k : Kore.Definition) (c : Semantics) : List (String × String × String) :=
  -- KCore names a sort without the KORE name's `Sort` prefix
  let named := fun (s : Srt) (n : String) => "Sort" ++ c.sortName s == n
  (Spec.subsortPairs k).filterMap fun (a, b) =>
    let an := match a with | .ctor A [] => A.ident.name | _ => toString (repr a)
    let bn := match b with | .ctor B [] => B.ident.name | _ => toString (repr b)
    if c.subsorts.any (fun (x, y) => named x an && named y bn) then none
    else some (if c.allColls.any (fun cs => named cs.sort bn) then "L15" else "subsort-drop", an, bn)

/-- The sorts `Γ` holds below KItem (`Semantics.sortsBelowKItem`) that are not below `SortKItem`
in the text's own relation (`Spec.subsortRel`: the written pairs, closed under transitivity), by
name. `Semantics.kitemOmitted` is the same question asked of the reader's record
(`Semantics.writtenKItem`) and its held pairs; the two lists differ only where a written path into
KItem passes through a pair the reader drops (`droppedSubsorts`). -/
def kitemOmittedText (k : Kore.Definition) (c : Semantics) : List String :=
  let rel := Spec.subsortRel k
  let below := rel.filterMap fun (a, b) => match a, b with
    | .ctor A [], .ctor B [] => if B.ident.name == "SortKItem" then some A.ident.name else none
    | _, _ => none
  (c.sortsBelowKItem.map c.sortName).filter fun n => !below.contains ("Sort" ++ n)

/-- A chosen finite reading of either list. -/
inductive Key where
  | spec (R : Spec.ReadingId)
  | conv (C : Spec.ConvReading)
  | hook (H : Spec.HookReadingId)

def allKeys : List Key :=
  [.spec .ctorNoConfusion, .spec .functionalAttr, .spec .totalAttr, .spec .injectiveAttr, .spec .freeSequences, .spec .ctorsForSort, .spec .cellSetDedup, .spec .tokenDistinctElements,
   .conv .appliedRuleBlocks, .conv .prioritySmaller, .conv .rulePriorityAttribute, .conv .rulePriorityOwise, .conv .unstatedPriority, .conv .predicateRequires, .conv .undefinedRhsDoesNotBlock,
   .conv .ctorOneValue, .conv .ctorDefined, .conv .overloadEqual,
   .conv .overloadEqualCoveredOnly, .conv .overloadDistinct, .conv .overloadAsWritten,
   .conv .eqNonExecInOrder, .conv .eqNonExecOutsideOrder, .conv .oneCellCollection, .conv .cellCollectionApart,
   .hook .cellCollHookCarries]

def Key.key : Key → String
  | .spec R => R.key
  | .conv C => C.key
  | .hook H => H.key

def keyOf? (s : String) : Option Key := allKeys.find? (·.key == s)

def defaultKeys : List Key :=
  [.spec .ctorNoConfusion, .spec .functionalAttr, .spec .totalAttr, .spec .injectiveAttr, .spec .freeSequences, .spec .ctorsForSort, .conv .appliedRuleBlocks, .conv .eqNonExecInOrder, .conv .prioritySmaller, .conv .rulePriorityAttribute, .conv .rulePriorityOwise, .conv .unstatedPriority, .conv .predicateRequires, .spec .tokenDistinctElements]

def specOf : Key → Option Spec.ReadingId
  | .spec R => some R
  | _ => none

def convOf : Key → Option Spec.ConvReading
  | .conv C => some C
  | _ => none

def hookOf : Key → Option Spec.HookReadingId
  | .hook H => some H
  | _ => none

def whyName : Spec.OpenWhy → String
  | .clash ns ow => s!"clash {ns}{if ow then " owise" else ""}"
  | .unread => "unread"
  | .form => "form"
  | .setVar => "set-variable"
  | .predicateRequires => "predicate-valued requires"
  | .dependsOn i => s!"depends-on {i}"

def stepOpenJson : Spec.StepOpen → Json
  | .rule i w => Json.mkObj [("rule", toJson i), ("why", toJson (whyName w))]
  | .closure S w => Json.mkObj [("closure", toJson (Kore.Printer.sort S)), ("why", toJson (whyName w))]
  | .injections ns => Json.mkObj [("injections", toJson ns)]

def eqOpenJson (k : Kore.Definition) (o : Spec.EqOpen) : Json :=
  match o with
  | .state i w => Json.mkObj [("axiom", toJson i), ("why", toJson (whyName w)), ("keys", toJson (o.keys k))]
  | .nonExec i => Json.mkObj [("axiom", toJson i), ("why", toJson "non-executable"), ("keys", toJson (o.keys k))]

/-- The indices of the equation axioms whose sentence in spec is not the written one: those with a
competitor (`Spec.eqState`). -/
def eqRestricted (k : Kore.Definition) : List Nat :=
  let es := Spec.eqns k
  es.filterMap fun r => match Spec.eqState es r with
    | .ok (_ :: _) => if Spec.eqSettled es r then some r.ad.index else none
    | _ => none

/-- The counts of a list of names, in order of first occurrence. -/
def countsJson (ns : List String) : Json :=
  Json.mkObj (ns.eraseDups.map fun n => (n, toJson (ns.count n)))

/-- Source labels in emission order. User clauses and rules retain their presentation
ids. Generated sort predicates have no clause presentation, so read the source clause
and compare it to the generated clause, including its priority. -/
private def sourceLabels (k : Kore.Definition) (d : KCore.Definition) :
    Array String × Array String := Id.run do
  let decls := k.axiomDecls
  let mut ids : Std.HashMap String (List Nat) := {}
  let mut overloads : Std.HashMap (String × String) (List Nat) := {}
  let mut predicates : Std.HashMap String (List (Nat × Parse.RawEqn)) := {}
  let predNames := d.sem.sortPreds.map (d.sem.symName ·.label)
  for ad in decls do
    if ad.module == d.pres.moduleName then
      if let some u := KoreAML.Parse.attrStr? ad.ax.attributes "UNIQUE'Unds'ID" then
        if !u.isEmpty then ids := ids.insert u (ad.index :: ids.getD u [])
      if let some pair := Parse.overloadSyms? ad.ax.attributes then
        overloads := overloads.insert pair (ad.index :: overloads.getD pair [])
    if let some eqn := Parse.rawEqn? ad.ax then
      if predNames.contains eqn.fn then
        predicates := predicates.insert eqn.fn ((ad.index, eqn) :: predicates.getD eqn.fn [])
  let label (name : String) (ns : List Nat) :=
    match ns with
    | [] => name
    | ns => name ++ "@" ++ ",".intercalate (ns.reverse.map toString)
  let N := Parse.namesOf k
  let mut fns := #[]
  for (fn, i) in d.sem.allFns.zipIdx do
    let name := d.sem.symName fn.label
    for (cl, j) in fn.clauses.zipIdx do
      let ns := match d.pres.fns[i]?.bind (·.clauses[j]?) with
        | some cp => match cp.overload with
          | some g => overloads.getD (name, g) []
          | none => ids.getD cp.info.uid []
        | none => (predicates.getD name []).filterMap fun (n, eqn) => do
          let (read, _) ← (Parse.clause? N d.pres.source eqn none).toOption
          guard (Parse.clauseSame read cl)
          return n
      fns := fns.push (label name ns)
  let rules := d.sem.rules.zipIdx.map fun (r, i) =>
    let name := match r.lhs with
      | .app h _ => d.sem.symName h
      | _ => "(pattern)"
    label name ((d.pres.rules[i]?.map fun rp => ids.getD rp.info.uid []).getD [])
  return (fns, rules.toArray)

/-- Items whose proof needs the overlap reading at the text's typed cell Sets. Use the declared sorts and symbols to
distinguish them from library Sets and from the other items labelled Coll-Axiom. -/
private def cellSetOverlapItems (k : Kore.Definition) (c : Semantics) : List (KoreAML.P × String) :=
  let sets := c.colls.filter (·.kind == .set)
  if sets.isEmpty then [] else
    let sigs := Spec.collAts k
    sets.flatMap fun s =>
      let key := srtOf c s.key
      let sig : Spec.CollSignature := ⟨⟨"SET.Set", srtOf c s.sort, c.symName s.unit,
        c.symName s.elem, c.symName s.concat⟩, some (key, key)⟩
      if sig ∈ sigs then [(Faithful.setElemAtomAx c s, "setElemAtomAx"), (Faithful.setDecompAx c s, "setDecompAx")] else []

structure PartReport where
  row : Json
  allWitnessed : Bool
  uncertified : Nat
  first : Option (String × KoreAML.Item)
  conditioned : List Json

/-- Search for a text witness once per own item. Only unsuccessful cons items enter the
conditional search. Every other missing witness remains an uncertified item. -/
private def partJsonWithOwn (isOwn : KoreAML.P → Bool) (w : KoreAML.Item → Option (String × Checker))
    (p : String × List KoreAML.Item) (labels : Array String := #[]) (overlapItems : List (KoreAML.P × String) := [])
    (classify : List KoreAML.Item → List (KoreAML.Item × List SubsortPair) := List.map (·, [])) :
    PartReport :=
  let ownIts := p.2.zipIdx.filter fun (it, _) => isOwn it.pat
  let ws := ownIts.map fun (it, i) =>
    let result := w it
    let display := if let some label := labels[i]? then { it with label } else it
    (display, result)
  let ok := ws.filterMap (·.2)
  let missing := (ws.filter (·.2.isNone)).map (·.1)
  let classified := if missing.isEmpty then [] else classify missing
  let bad := classified.filterMap fun (it, ps) => if ps.isEmpty then some it else none
  let conditioned := classified.filterMap fun (it, ps) => if ps.isEmpty then none else some <|
    Json.mkObj [("kind", toJson "conditioned"), ("part", toJson p.1), ("label", toJson it.label),
      ("rule", toJson it.rule), ("subsorts", toJson (ps.map fun (a, b) =>
        Json.mkObj [("from", toJson ("Sort" ++ a)), ("to", toJson ("Sort" ++ b))])),
      ("condition", toJson "subsort sentences with the kk:t399-inj-coherence-convention injection laws and kk:t401-inj-ctor-distinct apartness at these pairs"),
      ("citations", toJson ["kk:t241-kitem-nojunk-sort-left-out", "kk:t423-unstated-fact-conditional-end"])]
  let reasons := bad.filterMap fun it =>
    (overlapItems.lookup it.pat).map fun name => Json.mkObj [("label", toJson it.label),
      ("item", toJson name), ("cause", toJson
        ("needs hook reading " ++ Spec.HookReadingId.cellCollHookCarries.key ++ " (cellCollHookCarries ∈ Hs)"))]
  ⟨Json.mkObj ([("items", toJson p.2.length), ("detached", toJson (p.2.length - ownIts.length)),
    ("certified", toJson ok.length), ("conditioned", toJson conditioned.length),
    ("renEq", toJson (ok.filter (·.2 == .renEq)).length),
    ("renLe", toJson (ok.filter (·.2 == .renLe)).length),
    ("owiseEntailed", toJson (ok.filter (·.2 == .owiseEntailed)).length),
    ("iteArity", toJson (ok.filter (·.2 == .iteArity)).length),
    ("functionInstArity", toJson (ok.filter (·.2 == .functionInstArity)).length),
    ("consEntailed", toJson (ok.filter (·.2 == .consEntailed)).length),
    ("closureEntailed", toJson (ok.filter (·.2 == .closureEntailed)).length),
    ("closureMatched", toJson (ok.filter (·.2 == .closureMatched)).length),
    ("by_source", countsJson (ok.map (·.1))),
    ("uncertified", toJson bad.length),
    ("uncertified_by_rule", countsJson (bad.map (·.rule))),
    ("labels", toJson ((bad.take 3).map fun it => (it.label.take 200).toString))] ++
    (if reasons.isEmpty then [] else [("uncertified_causes", toJson reasons)])),
   missing.isEmpty, bad.length, bad.head?.map (p.1, ·), conditioned⟩

/-- Report one part under a supplied witness search and optional classification of its misses. -/
def partJson (k : Kore.Definition) (c : Semantics) (w : KoreAML.Item → Option (String × Checker))
    (p : String × List KoreAML.Item) (labels : Array String := #[])
    (classify : List KoreAML.Item → List (KoreAML.Item × List SubsortPair) := List.map (·, [])) :
    Json × Nat × Option (String × KoreAML.Item) :=
  let report := partJsonWithOwn (own k c) w p labels (classify := classify)
  (report.row, report.uncertified, report.first)

/-- The first conjunct of `detachedB` that fails, in its order. -/
def detachedWhy (c : Semantics) (ss : List Srt) (ks : List Sym) : Option String :=
  [("sortsB", DetachedB.sortsB c ss ks), ("hooks", ks.all fun k => hookSigs.any (·.name == k)),
   ("colls", builtinColls.all fun k => DetachedB.sOK c ss ks k.sort || (Faithful.collAxioms c k).isEmpty),
   ("listsB", DetachedB.listsB c ss ks), ("valuesB", DetachedB.valuesB c ss ks),
   ("graphsB", DetachedB.graphsB c ss ks)].findSome? fun (n, b) => if b then none else some n

/-- A reject's cause, as `reject` prints it. -/
def rejectJson (why : Option String) (first : Option (String × KoreAML.Item)) : Json :=
  match why, first with
  | some w, _ => Json.mkObj [("part", toJson "detachedB"), ("check", toJson w)]
  | none, some (n, it) => Json.mkObj [("part", toJson n), ("rule", toJson it.rule),
      ("label", toJson (it.label.take 200).toString)]
  | none, none => Json.null

/-- The symbol an attribute `name{}(e{}())` of the sort named `C` names, by either keyword. -/
def sortAttrSym? (k : Kore.Definition) (C : String) (name : String) : Option String :=
  (Spec.sortDeclAttrs k C).findSome? fun as => as.findSome? fun a =>
    if a.head.ident.name = name then
      match a.sorts, a.args with
      | [], [.app e [] []] => some e.ident.name
      | _, _ => none
    else none

/-- How far the text's collections by hook (`Spec.collAts`, kk:t34-collection-values `[ruling.kore]`
(2): every choice of symbols hooked with the domain's unit, element and concat hooks) are from its
collections by attribute (the sort's `unit{}`, `element{}` and `concat{}`, which the semantics'
`CollSig` is read from):
- `multi`: the sorts `collAts` gives more than one triple at;
- `off_attr`: the sorts with a triple that is not the sort's three attributes (one missing counts),
  each with the triple and the attributes. -/
def collAtsJson (k : Kore.Definition) : Json :=
  let cs := Spec.collAts k
  let sorts := (cs.map (·.S)).eraseDups
  let multi := sorts.filter fun S => (cs.filter (·.S == S)).length > 1
  let attrs (S : Kore.KSort) : List (Option String) := match S with
    | .ctor C _ => ["unit", "element", "concat"].map (sortAttrSym? k C.ident.name)
    | .var _ => [none, none, none]
  let off := cs.filter fun c => attrs c.S != [some c.unit, some c.elem, some c.concat]
  Json.mkObj [("collAts", toJson cs.length), ("sorts", toJson sorts.length),
    ("multi", toJson (multi.map Kore.Printer.sort)),
    ("off_attr_sorts", toJson ((off.map (·.S)).eraseDups.map Kore.Printer.sort)),
    ("off_attr", Json.arr (off.map fun c => Json.mkObj [("sort", toJson (Kore.Printer.sort c.S)),
      ("hooked", toJson [c.unit, c.elem, c.concat]),
      ("attributes", toJson ((attrs c.S).map fun o => o.getD ""))]).toArray)]

/-- A verdict's row. -/
def verdictJson (acc : Bool) (uncertified : Nat) (reject : Json) : Json :=
  Json.mkObj [("accepted", toJson acc), ("uncertified", toJson uncertified), ("reject", reject)]

/-- One representation for a witnessed contradiction, including at a reader stop. -/
def conflictJson (source : NoModelCheck.ConflictScope) : Json :=
  let (part, what) := match source with
    | .specFull => ("specFull", "contradiction derived")
    | .reading C => ("reading", "no model under " ++ C.key)
    | .specReading R => ("reading", "no model under " ++ R.key)
  Json.mkObj [("part", toJson part), ("kind", toJson Parse.RefusalKind.unsupported.name), ("what", toJson what)]

private def locationJson (w : Reverse.WrittenAt) : Json := Json.mkObj [
  ("module", toJson w.module), ("sentence_index", toJson w.sentenceIndex),
  ("axiom_index", toJson w.axiomIndex)]

private def originJson (s : Reverse.Source) (i : Nat) : Json := Json.mkObj [
  ("occurrence", toJson i), ("generator", toJson s.generator), ("reading", toJson s.reading),
  ("written", toJson (s.written.map locationJson)), ("declaration", toJson s.declaration),
  ("instance", toJson (s.instanceAx.map fun ax => Kore.Printer.sentence (.axiom ax)))]

private structure Coverage where
  certified : Nat := 0
  gaps : Array Nat := #[]
  first : Option Json := none
  deriving Inhabited

/-- Count occurrences, retaining their indices and the complete first uncovered source of each family. -/
private def coverageJson (xs : List (Reverse.Source × Bool)) : Json := Id.run do
  let mut counts : Std.HashMap String Coverage := {}
  for ((s, ok), i) in xs.zipIdx do
    let old := counts.getD s.family {}
    let row := if ok then { old with certified := old.certified + 1 } else
      { old with gaps := old.gaps.push i, first := old.first.orElse fun _ => some (originJson s i) }
    counts := counts.insert s.family row
  return Json.mkObj (counts.toList.map fun (family, row) => (family, Json.mkObj [
    ("certified", toJson row.certified), ("uncovered", toJson row.gaps.size),
    ("first_uncovered", toJson row.first), ("uncovered_occurrences", toJson row.gaps)]))

/-- The reverse check is independent of both forward verdicts. Fixed schema instances join the
finite occurrences. Counts of parameterized generators use all-instance certificates. -/
private def reverseJson (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : Json := Id.run do
  let finite := Reverse.finiteIndex Rs Cs k
  let (idx, images) := Reverse.prepareOccurrences k c finite
  let check := Reverse.checkPattern idx images
  let schemas := Reverse.schemaIndex Rs Cs Hs k
  let fixed := schemas.filterMap fun
    | .fixed s φ => some (s, check φ)
    | _ => none
  let parameterized := schemas.filterMap fun s => match s with
    | .fixed .. => none
    | _ => some (s.source, s.allChecked check)
  let rows := finite.map fun x => (x.origin, check x.item.pat)
  let mut images : Std.HashMap Nat (Array Nat) := {}
  for (row, i) in finite.zipIdx do
    if let some w := row.origin.written then
      images := images.insert w.axiomIndex ((images.getD w.axiomIndex #[]).push i)
  let dropped := (Reverse.droppedIndex k).map fun (w, why) => Json.mkObj [
    ("written", toJson (w.map locationJson)), ("dropped_by", toJson why),
    ("emitted_occurrences", toJson (w.elim #[] fun l => images.getD l.axiomIndex #[]))]
  return Json.mkObj [
    ("spec_readings", toJson (Rs.map (·.key))), ("convention_readings", toJson (Cs.map (·.key))),
    ("hook_readings", toJson (Hs.map (·.key))), ("finite", coverageJson (rows ++ fixed)),
    ("parameterized_generators", coverageJson parameterized), ("dropped_axioms", toJson dropped)]
/-- A disputed fixed graph, with its reading and a tuple that distinguishes it. -/
private structure GraphPoint where
  key : String
  head : Sym
  args : List GroundTerm
  result : Option GroundTerm

private def bytes (s : String) := bytesV s.toList

private def graphPoints : List GraphPoint :=
  [⟨"kk:t445-bytes2int-empty#zero", bytes2Int, [bytes "", .ctor bigEndianBytes [], .ctor signedBytes []], some (int 0)⟩,
   ⟨"kk:t178-replaceat-end-bound#description", bytesReplaceAt, [bytes "ab", int 1, bytes "x"], some (bytes "ax")⟩,
   ⟨"kk:t447-replaceat-memset-negative-start#no-value", bytesReplaceAt, [bytes "abc", int (-1), bytes "xy"], none⟩,
   ⟨"kk:t448-replaceat-empty-off-range#letter", bytesReplaceAt, [bytes "a", int 2, bytes ""], none⟩,
   ⟨"kk:t181-pad-at-least#fewest", bytesPadLeft, [bytes "a", int 2, int 120], some (bytes "xa")⟩,
   ⟨"kk:t181-pad-at-least#fewest", bytesPadRight, [bytes "a", int 2, int 120], some (bytes "ax")⟩]

open ML in
/-- The readings witnessed by sorted, own equations of the fixed hook graph. -/
def fixedGraphReadings (c : Semantics) (isOwn : KoreAML.P → Bool) : List String :=
  (graphPoints.filterMap fun p => do
    let sig ← lookupSig hookSigs p.head
    guard (c.sortsOf p.args == some sig.args)
    let answer ← hook p.head p.args
    let agrees : Bool := match answer, p.result with
      | some v, some w => GroundTerm.cmp v w == .eq
      | none, none => !silent p.head p.args
      | _, _ => false
    guard agrees
    let rhs := answer.elim (⊥ : KoreAML.P) (KCore.den c)
    guard (isOwn (KoreAML.den (Faithful.symApp c p.head (GroundTerm.koreList c p.args)) ≡ rhs))
    return p.key).eraseDups

private inductive FnDetStatus where
  | proved | refuted | unresolved
  deriving BEq

private def FnDetStatus.name : FnDetStatus → String
  | .proved => "proved"
  | .refuted => "refuted"
  | .unresolved => "open"

/-- Probe the two matches of a two-key map. Values at and next to integer literals
in a requires can put both entries on the same side of its guard. -/
private def mapProbes (fn : Fn) : List (List GroundTerm) := Id.run do
  if fn.args != [Srt.map] then return []
  let bounds := (fn.clauses.flatMap fun cl => subtermsList cl.req.toList).filterMap fun
    | .dv _ (.int n) => some n
    | _ => none
  let item := fun n => GroundTerm.inj Srt.int Srt.kitem (int n)
  return (0 :: bounds.flatMap (fun n => [n, n-1, n+1])).eraseDups.map fun n =>
    [.map Srt.map [(item 1, item n), (item 2, item n)]]

/-- Search exhibited argument tuples and map probes with finite fuel. A miss
leaves the hypothesis open. A hit supplies the premises of `not_fnDet_of_conflictAt`. -/
private def fnConflict? (c : Semantics) : Option String := do
  guard (CExec.execReady c)
  let fuel := 12
  c.fns.findSome? fun fn => do
    guard (!fn.clauses.isEmpty)
    let tuples := (fn.args.mapM (Parse.exhibit? c)).toList ++ mapProbes fn
    tuples.findSome? fun vs => do
      let (r, r') ← CExec.conflictAt? c fuel fn.label vs
      return s!"not_fnDet_of_conflictAt (fuel={fuel}, function={c.symName fn.label}, args={repr vs}, results={repr r}, {repr r'})"

/-- Proofs and witnessed refutations of determinism on the semantics of this row. -/
private def fnDetEvidence (c : Semantics) (core : Bool) : FnDetStatus × String := Id.run do
  if c.fns.all (·.clauses.isEmpty) then
    return (.proved, "fnDet_of_agree (no user clauses)")
  if core && Det.fnDetCheck c then
    return (.proved, "fnDet_of_check")
  -- coreOK supplies sortedOK, srReady and MatchCtxO even in the presence of overloads
  -- (the same construction as fnModel_noTotal in TiePairs).
  let sortedMatch := core || (c.sortedOK && c.srReady && c.matchReady)
  let noEx := c.fns.all fun fn => fn.clauses.all (·.exs.isEmpty)
  let agree := c.agreeObligationsI
  let matchDebt := c.matchObligationsL
  if sortedMatch && noEx && agree.isEmpty && matchDebt.isEmpty then
    return (.proved, "clausesAgree_of_IO + matchIndependentAll_of_L + fnDet_of_coherent")
  if c.okM && c.srReady && c.matchReady && c.clausesFixed && c.agreeObligations.isEmpty then
    return (.proved, "coherentAll_of_nil_okM + fnDet_of_coherent")
  if let some witness := fnConflict? c then
    return (.refuted, witness)
  return (.unresolved, s!"coherence checks open (sorted match context={sortedMatch}, FnsNoExs={noEx}, agreeObligationsI={agree.map c.symName}, matchObligationsL={matchDebt})")

/-- The model theorem takes schemas at this pair. The step theorem takes schemas at every
accepted pair. A successful local fallback check supplies only the former premise. -/
def hypothesisReport (k : Kore.Definition) (c : Semantics) (accepted : Bool) : List (String × Json) := Id.run do
  let core := c.coreOK
  let (fnStatus, fnCheck) := fnDetEvidence c core
  let silent := silentHooksDetached k
  let covered := functionsCovered c
  let rules := c.owedRules
  let clauses := c.remainingOwedClauses
  let arity := (true, "schemaDvArity (all pairs)")
  let localSchemas : List (String × Bool × String) := [
    ("SchemaDvArity", arity),
    ("SchemaNonFreeDomains", false, "hook and implemented parameter graphs, value singletonhood and apartness"),
    ("SchemaFallback", silent && covered, s!"schemaFallback_of_checks (silentHooksDetached={silent}, functionsCovered={covered})")]
  let checks := [("tieCheck", accepted, "tieCheck_eq_witness")] ++ localSchemas ++ [
    ("SchemaDvArity_all", arity),
    ("SchemaNonFreeDomains_all", false, "no theorem for every accepted pair"),
    ("SchemaFallback_all", false, "no theorem for every accepted pair"),
    ("coreOK", core, "Semantics.coreOK"),
    ("FnDet", fnStatus == .proved, fnCheck),
    ("ruleDecision", rules.isEmpty, s!"openRules_of_owed (owedRules={rules})"),
    ("clauseDecision", clauses.isEmpty, s!"openClauses_of_remainingOwed (remainingOwedClauses={clauses})")]
  let remaining := fun (xs : List (String × Bool × String)) => (xs.filter fun p => !p.2.1).map (·.1)
  let openNames := remaining checks
  let ownGoals := remaining localSchemas
  let registry := if fnStatus == .refuted then "registry conservativity inapplicable (FnDet refuted)"
    else
      let goals := remaining [("FnDet", fnStatus == .proved, fnCheck), ("coreOK", core, "")]
      "registry part by conservativity" ++ (if goals.isEmpty then "" else " under " ++ " and ".intercalate goals)
  let guarantee := "Γown at the model's H" ++ (if ownGoals.isEmpty then "" else " under " ++ " and ".intercalate ownGoals) ++ "; " ++ registry
  return [
    ("quantified", Json.mkObj [
      ("Inhabited", toJson "for every inhabited model carrier M"),
      ("modelOfTheory", toJson "for every model of the selected theory and H agreeing on its own free parameter graphs"),
      ("freeParameterGraphs", toJson ((freeParameters c).map fun p => c.symName p.sig.name)),
      ("StepBy", toJson "for every step under the same H from x to y by rule r with substitution σ")]),
    ("hypotheses", Json.mkObj (checks.map fun (name, discharged, evidence) =>
      (name, Json.mkObj ([("discharged", toJson discharged), ("check", toJson evidence)] ++
        (if name == "FnDet" then [("status", toJson fnStatus.name)] else []))))),
    ("undischarged", toJson openNames),
    ("verdict", toJson (if !accepted then "rejected" else if openNames.isEmpty then "unconditional" else "conditional")),
    ("guarantee", if accepted then toJson guarantee else Json.null)]

def run (Ks : List Key) (file : String) : IO Json := do
  let t0 ← IO.monoMsNow
  let Rs := Ks.filterMap specOf
  let Cs := Ks.filterMap convOf
  let base : List (String × Json) :=
    [("file", toJson file), ("readings", toJson (Ks.map (·.key)))]
  let unread := [("verdict", toJson "rejected"), ("guarantee", Json.null),
    ("hypotheses", Json.null), ("undischarged", Json.null), ("quantified", Json.null)]
  let text ← IO.FS.readFile file
  match Kore.parseDefinition text with
  | .error e =>
    return Json.mkObj (base ++ unread ++ [("read", toJson "read-error"), ("reason", toJson (e.take 160).toString)])
  | .ok k =>
  match Parse.parse k with
  | .error r =>
    let rs := Parse.configuredRefusals k
    let verdicts :=
      if r.reason == .functionBoundConflict then
        let reject := conflictJson .specFull
        let verdict := Json.mkObj [("accepted", toJson false), ("uncertified", Json.null), ("reject", reject)];
        [("accepted", toJson false), ("sound", verdict), ("complete", verdict), ("unsupported", Json.arr #[reject])]
      else []
    return Json.mkObj (base ++ unread ++ verdicts ++ [("read", toJson "refused"), ("reason", toJson (r.toText.take 160).toString),
      ("refusals", Json.arr (rs.map fun r => Json.mkObj [("reason", toJson r.reason.name),
        ("kind", toJson r.reason.kind.name), ("ticket", toJson r.reason.ticket)]).toArray)])
  | .ok d =>
    let c := d.sem
    let t1 ← IO.monoMsNow
    let gs := groups Rs Cs k
    let I := index (kgroups gs)
    let ss := detSorts k
    let ks := detSyms k
    let isOwn := DetachedB.clean c ss ks
    let X := consIndex c
    let det := detachedB c ss ks
    -- `parts c = partsSound c ++ [closurePart c]` (`parts_eq`)
    let (fns, rules) := sourceLabels k d
    let psS := (partsSound c).map fun p =>
      let labels := if p.1 == "fns" then fns else if p.1 == "rules" then rules else #[]
      (p.1, partJsonWithOwn isOwn (witnessItemIdx I X k c) p labels
        (if p.1 == "colls" then cellSetOverlapItems k c else [])
        (if p.1 == "cons" then classifyMissingCons k I X else List.map (·, [])))
    -- the closure's one item, by `closureWitness`
    let psC := [closurePart c].map fun p => (p.1, partJsonWithOwn isOwn (fun _ => closureWitnessIdx I X Cs k c) p)
    let ps := psS ++ psC
    let first := ps.findSome? (·.2.first)
    let firstS := psS.findSome? (·.2.first)
    let conditioned := psS.flatMap (·.2.conditioned)
    let why := detachedWhy c ss ks
    let unc : List (String × PartReport) → Nat := fun qs =>
      qs.foldl (fun n q => n + q.2.uncertified) 0
    -- `tieCheckSound`, by `tieCheckSound_eq_witness`: every own item of `partsSound` has a witness
    let scope := NoModelCheck.conflictScope? Rs Cs k
    let conflict := scope.isSome
    let conflictJ := scope.elim Json.null conflictJson
    let tokens := claimedTokenSorts k c
    let tokenOK := tokenReadingOK Rs k c
    let needed := Spec.ReadingId.tokenDistinctElements.key
    let domainReadings := (if tokens.isEmpty then [] else [needed]) ++ fixedGraphReadings c isOwn
    let reject (bad : Option (String × KoreAML.Item)) :=
      if !tokenOK then Json.mkObj [("part", toJson "SchemaDomains"), ("what", toJson ("needs reading " ++ needed))]
      else if conflict then conflictJ
      else if why.isSome || bad.isSome then rejectJson why bad
      else conditioned.headD Json.null
    let gatesOK := tokenOK && !conflict && det
    let accS := gatesOK && psS.all (·.2.allWitnessed)
    -- `tieCheckComplete`, by `closurePass_eq_witness`: and the closure's item, if own, has one
    let accC := accS && psC.all (·.2.allWitnessed)
    -- `tieCheck Rs Cs k c`, by `tieCheck_eq_witness`: every own item has a witness
    let acc := accC
    let fbEmpty := c.allFns.isEmpty && hookSigs.all fun h => ks.contains h.name
    let firstJ : Json := match first with
      | some (n, it) => Json.mkObj [("part", toJson n), ("rule", toJson it.rule),
          ("label", toJson (it.label.take 200).toString)]
      | none => Json.null
    let stepOpenJ := Json.arr ((Spec.stepOpen k).map stepOpenJson).toArray
    -- the run's sort: the top cell's, as the reader names it (`Faithful.stepClosureItem`'s sort)
    let runSort := KCore.srtOf c topCellSort
    let atRun : Spec.StepOpen → Bool
      | .rule i _ => (Spec.rules k).any fun r => r.ad.index == i && Spec.reaches r runSort
      | .closure S _ => decide (S = runSort)
      | .injections _ => false
    let stepOpenRunJ := Json.arr (((Spec.stepOpen k).filter atRun).map stepOpenJson).toArray
    let unformedJ := (Spec.stepUnformed k).map fun o => Json.mkObj [("ticket", toJson "param-sort-closure"),
      ("what", toJson "sentence of a rule with sort parameters, not formed"), ("sentence", stepOpenJson o)]
    let rest : List (String × Json) := hypothesisReport k c acc ++ [("read", toJson "ok"), ("detachedB", toJson det),
      ("detached", Json.mkObj [("sorts", toJson ss.length), ("syms", toJson ks.length)]),
      ("sources", Json.mkObj (gs.map fun g => (g.1, toJson g.2.length))),
      ("parts", Json.mkObj (ps.map fun p => (p.1, p.2.row))),
      ("first_uncertified", firstJ), ("conditioned", toJson conditioned),
      ("accepted_if_conditioned", toJson (gatesOK && first.isNone)),
      ("closure_family", Json.mkObj [("gates", toJson (ClosureEntail.gates Cs k c)),
        ("closure_free", toJson (Spec.closureFree (Spec.rules k) runSort)),
        ("matched", toJson (closureMatched Cs k c)),
        ("spec_rules", toJson (Spec.rules k).length), ("rules", toJson c.rules.length),
        ("priorities", toJson (c.rules.map (·.prio)).eraseDups.length)]),
      ("bool_closed_conv", if c.litSort Srt.bool then
          -- The second source in groups is the convention group.
          let conv := I.groupAt 1
          let it := patItem "bool-closed" "Bool-Closed" (Faithful.boolClosed c)
          toJson (certifyGIdx conv (kp it.pat) || (consWitnessIdx conv X it).isSome) else Json.null),
      ("sound", verdictJson accS (unc psS) (if accS then Json.null else reject firstS)),
      ("complete", verdictJson accC (unc ps) (if accC then Json.null else reject first)),
      ("domain_readings", toJson domainReadings),
      ("accepted", toJson acc),
      ("reverse", reverseJson Rs Cs (Ks.filterMap hookOf) k c),
      ("unsupported", Json.arr (((droppedSubsorts k c).map fun ((t, a, b) : String × String × String) =>
        Json.mkObj [("ticket", toJson t), ("what", toJson "written subsort the reader drops"),
          ("subsort", toJson s!"{a} < {b}")]) ++ unformedJ ++ (if conflict then [conflictJ] else [])).toArray),
      ("kitem_omitted", toJson (c.kitemOmitted.map c.sortName)),
      ("kitem_omitted_text", toJson (kitemOmittedText k c)),
      ("kitem_nojunk_omitted", toJson (((Parse.tokKItemOmitted k d).flatMap (·.2)).map (·.1)).eraseDups),
      ("step_open", stepOpenJ),
      ("step_open_run_sort", stepOpenRunJ),
      ("eq_open", Json.arr ((Spec.eqOpen k).map (eqOpenJson k)).toArray),
      ("eq_restricted", toJson (eqRestricted k)),
      ("coll_ats", collAtsJson k),
      ("schemas", Json.mkObj [("SchemaDvArity", toJson "applies"), ("SchemaDomains", toJson "applies"),
        ("SchemaFallback", toJson (if fbEmpty then "empty" else "applies"))])]
    -- the row is computed before the clock is read: the branch reads it
    if (Json.mkObj rest).compress.isEmpty then IO.eprintln s!"{file}: empty row"
    let t2 ← IO.monoMsNow
    return Json.mkObj (base ++ rest ++
      [("ms", toJson (t2 - t0)), ("ms_read", toJson (t1 - t0)), ("ms_tie", toJson (t2 - t1))])

end TieCount

def main (argv : List String) : IO UInt32 := do
  let (flags, files) := argv.partition (·.startsWith "--readings=")
  let mut Ks := TieCount.defaultKeys
  let envKeys ← IO.getEnv "TIECOUNT_READINGS"
  let selections := if flags.isEmpty then envKeys.toList.map ("--readings=" ++ ·) else flags
  for f in selections do
    let keys := ((f.drop "--readings=".length).toString.splitOn ",").filter (· ≠ "")
    match keys.mapM TieCount.keyOf? with
    | some ks => Ks := ks
    | none => IO.eprintln s!"unknown reading in {f}"; return 2
  let mut unconditional := 0
  let mut conditional := 0
  for f in files do
    let j ← TieCount.run Ks f
    match j.getObjValAs? String "verdict" with
    | .ok "unconditional" => unconditional := unconditional + 1
    | .ok "conditional" => conditional := conditional + 1
    | _ => pure ()
    IO.println j.compress
    (← IO.getStdout).flush
  IO.eprintln s!"{unconditional} unconditional / {conditional} conditional"
  return 0
