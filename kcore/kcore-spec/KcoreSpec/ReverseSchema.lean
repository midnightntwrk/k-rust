import KcoreSpec.ReverseIndex
import KcoreSpec.ReverseCertificate

set_option autoImplicit false

namespace KCore.Reverse

open ML KoreAML Spec

/-- Parameters of one schema occurrence. The generator retains the declaration, selected
reading and sort. These arguments distinguish instances even for unwritten literal spellings. -/
inductive Arguments where
  | fixed
  | variableAt (x : EVar)
  | spelling (s : String)
  | spellings (s t : String)
  | literals (ls : List Lit)
  | lengths (n m : Nat)
  | ground (s : Kore.KSort)
  deriving Repr

/-- A source of the non-list disjuncts of the selected theory. The finite schemas for
nilpotence and the two conditional branches carry their actual translated instance. -/
inductive Schema where
  | fixed (source : Source) (pat : P)
  | definedAt (reading : Option String)
  | dvArity
  | hookTuple (d : SymDecl)
  | intOne (s : Kore.KSort)
  | intApart (s : Kore.KSort)
  | intSame (s : Kore.KSort)
  | infinityOne (s : Kore.KSort)
  | infinityApart (s : Kore.KSort)
  | infinitySame (s : Kore.KSort)
  | stringOne (s : Kore.KSort)
  | stringApart (s : Kore.KSort)
  | distinctCollections (c : CollSignature)
  | nextArity
  | closure (reading : Option ConvReading) (mode : AppReading) (free : Bool)

/-- Identify the generator independently of an instance. -/
def Schema.source : Schema → Source
  | .fixed s _ => s
  | .definedAt r => { family := "definedness", generator := "itemsPremises / hookPremises", reading := r }
  | .dvArity => { family := "literal arity", generator := "dvArityAll" }
  | .hookTuple d => { family := "hook graph", generator := "hookLitAxiom?", declaration := some d.name }
  | .intOne s => atSort "Int singleton" "dvOneAx" s
  | .intApart s => atSort "Int apartness" "dvApartAx" s
  | .intSame s => atSort "Int spelling equality" "dvSameAx" s
  | .infinityOne s => atSort "Float infinity singleton" "dvOneAx" s
  | .infinityApart s => atSort "Float infinity apartness" "dvApartAx" s
  | .infinitySame s => atSort "Float infinity spelling equality" "dvSameAx" s
  | .stringOne s => atSort "String singleton" "dvOneAx" s
  | .stringApart s => atSort "String apartness" "dvApartAx" s
  | .distinctCollections c =>
    { family := "distinct collections", generator := "collDistinctAxAt",
      declaration := some (String.intercalate " " [c.dom, Kore.Printer.sort c.S, c.unit, c.elem,
        c.concat, Kore.Printer.sort c.keySort, Kore.Printer.sort c.valueSort]) }
  | .nextArity => { family := "ground next arity", generator := "closureSchema" }
  | .closure r _ _ => { family := "ground closure", generator := "closureSchema", reading := r.map (·.key) }
where
  atSort (family generator : String) (s : Kore.KSort) : Source :=
    { family, generator, declaration := some (Kore.Printer.sort s) }

/-- Generate the selected instance, checking the same syntax, reach and silence conditions
as its source. A call at an inapplicable tuple or sort emits no pattern. -/
def Schema.emit (k : Kore.Definition) (schema : Schema) (args : Arguments) : Option P := do
  let image := fun ax => (readingItem k "kk:t405-hook-attribute" ax).pat
  match schema, args with
  | .fixed _ φ, .fixed => return φ
  | .definedAt _, .variableAt x => return @definedness KoreAML.Sym _ x
  | .dvArity, .spelling s => return (dvArityItem s).pat
  | .hookTuple d, .literals ls => return image (← hookLitAxiom? d ls)
  | .intOne S, .spelling s =>
    guard (intTok? s).isSome
    return image (dvOneAx S s)
  | .intApart S, .spellings s t =>
    let i ← intTok? s
    let j ← intTok? t
    guard (i != j)
    return image (dvApartAx S s t)
  | .intSame S, .spellings s t =>
    let i ← intTok? s
    let j ← intTok? t
    guard (i == j && s != t)
    return image (dvSameAx S s t)
  | .stringOne S, .spelling s => return image (dvOneAx S s)
  | .infinityOne S, .spelling s =>
    guard (infinityValue? s).isSome
    return image (dvOneAx S s)
  | .infinityApart S, .spellings s t =>
    let v ← infinityValue? s
    let w ← infinityValue? t
    guard (v != w)
    return image (dvApartAx S s t)
  | .infinitySame S, .spellings s t =>
    let v ← infinityValue? s
    let w ← infinityValue? t
    guard (v == w && s != t)
    return image (dvSameAx S s t)
  | .stringApart S, .spellings s t =>
    guard (s != t)
    return image (dvApartAx S s t)
  | .distinctCollections c, .lengths n m =>
    return (readingItem k (c.ruling "kk:t34-collection-values")
      (collDistinctAxAt c n m c.keySort c.valueSort)).pat
  | .nextArity, .ground S =>
    guard (groundSort k.sortDecls S)
    return (nextArityItem [] S).pat
  | .closure _ mode free, .ground S =>
    guard (groundSort k.sortDecls S)
    let rs := rules k
    guard (closureFree rs S == free)
    let ax ← closureAxiom? rs mode S
    return (axiomItem k ⟨0, "kk:t02-step-successors", ax⟩).pat
  | _, _ => none

private def hookSchemas (k : Kore.Definition) (reach : HookReach) (reading : Option String) :
    List Schema :=
  (symDecls k).flatMap fun d =>
    if hookReach? k d != some reach then [] else
      let tuple := match hookOf? d with
        | some (_, sig) =>
          if reach == .spec && (sig.result :: sig.args).all litSorts.contains then [Schema.hookTuple d] else []
        | none => []
      tuple ++ (nilpotentAxiom? k d).toList.map fun ax =>
        .fixed
          { family := "hook nilpotence", generator := "nilpotentAxiom?", reading,
            declaration := some d.name, instanceAx := some ax }
          (readingItem k (reading.getD "kk:t405-hook-attribute") ax).pat

private def iteSchemas (k : Kore.Definition) : List Schema :=
  (symDecls k).flatMap fun d => (iteCondition? k d).toList.flatMap fun B =>
    [false, true].map fun b =>
      .fixed
        { family := "conditional branch", generator := "iteBranch",
          declaration := some s!"{d.name} {Kore.Printer.sort B} {b}" } (iteBranch d.name B b)

/-- The schema generators in specFull and the selected readings. An entry for a conditional
generator describes its parameter space. Only a successful emit is a theory occurrence. -/
def schemaIndex (Rs : List ReadingId) (Cs : List ConvReading) (Hs : List HookReadingId)
    (k : Kore.Definition) : List Schema :=
  [.definedAt none, .dvArity, .nextArity, .closure none .appliedBlocks true] ++
  hookSchemas k .spec none ++
  ((intSorts k).flatMap fun s => [.intOne s, .intApart s, .intSame s]) ++
  ((hookedSorts k "STRING.String").flatMap fun s => [.stringOne s, .stringApart s]) ++
  ((hookedSorts k "FLOAT.Float").flatMap fun s => [.infinityOne s, .infinityApart s, .infinitySame s]) ++
  ((collAts k).map Schema.distinctCollections) ++ iteSchemas k ++
  ((liveReadings Rs).map fun r => .definedAt (some r.key)) ++
  (Cs.flatMap fun c => [Schema.definedAt (some c.key)] ++ (match c with
    | .appliedRuleBlocks => [.closure (some c) .appliedBlocks false]
    | .undefinedRhsDoesNotBlock => [.closure (some c) .undefinedRhs false]
    | _ => [])) ++
  (Hs.flatMap fun h => match h with
    | .cellCollHookCarries => [.definedAt (some h.key)] ++
      hookSchemas k .cellColl (some h.key) ++ hookSchemas k .foreign (some h.key))

/-- The origin and the supplied parameters of every schema occurrence at these arguments. -/
def schemaInstances (Rs : List ReadingId) (Cs : List ConvReading) (Hs : List HookReadingId)
    (k : Kore.Definition) (args : Arguments) : List (Source × Arguments × P) :=
  (schemaIndex Rs Cs Hs k).filterMap fun s => (s.emit k args).map (s.source, args, ·)

/-- A fixed schema has one instance. Definedness and domain-value arity have a certificate
uniform in their parameter. Other parameterized generators have no all-instance certificate here. -/
def Schema.allChecked (check : P → Bool) : Schema → Bool
  | .fixed _ φ => check φ
  | .definedAt _ | .dvArity => true
  | _ => false

/-- Each generator the report counts as certified supplies a check for every emitted instance. -/
theorem Schema.allChecked_sound {k : Kore.Definition} {c : Semantics} {Rs Cs Hs} {s : Schema}
    (h : s.allChecked (certifies Rs Cs Hs k c) = true) {a : Arguments} {φ : P}
    (he : s.emit k a = some φ) : certifies Rs Cs Hs k c φ = true := by
  cases s <;> simp only [allChecked, Bool.false_eq_true] at h
  all_goals try contradiction
  all_goals cases a <;> simp [emit] at he
  all_goals subst φ
  · exact h
  · simp [certifies, prepareOccurrences, checkPattern, definedness_checked]
  · simp [certifies, prepareOccurrences, checkPattern, dvArity_checked]

end KCore.Reverse
