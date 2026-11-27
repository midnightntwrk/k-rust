import KcoreSpec.Parse
import KcoreSpec.KItemWritten

open KCore KCore.TieCheck

namespace ConditionedConsTest

/-- The empty compiled module supplies the required prelude and configuration.
These handwritten predicate equations use the injection only in their match on K. -/
private def additions (written : Bool) : String := r#"[] module PROBE
  sort SortPebble{} []
  symbol LblisPebble{}(SortK{}) : SortBool{} [function{}(), functional{}(), total{}()]
  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \and{R}(\in{SortK{}, R}(X0:SortK{},
      kseq{}(inj{SortPebble{}, SortKItem{}}(VarPebble:SortPebble{}), dotk{}())), \top{R}())),
    \equals{SortBool{}, R}(LblisPebble{}(X0:SortK{}),
      \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}())))
    [UNIQUE'Unds'ID{}("pebble-true")]
  axiom{R} \implies{R}(
    \and{R}(\not{R}(\or{R}(\exists{R}(Var'Unds'Gen0:SortPebble{},
      \and{R}(\top{R}(), \and{R}(\in{SortK{}, R}(X0:SortK{},
        kseq{}(inj{SortPebble{}, SortKItem{}}(Var'Unds'Gen0:SortPebble{}), dotk{}())), \top{R}()))), \bottom{R}())),
      \and{R}(\top{R}(), \and{R}(\in{SortK{}, R}(X0:SortK{}, VarK:SortK{}), \top{R}()))),
    \equals{SortBool{}, R}(LblisPebble{}(X0:SortK{}),
      \and{SortBool{}}(\dv{SortBool{}}("false"), \top{SortBool{}}())))
    [owise{}(), UNIQUE'Unds'ID{}("pebble-false")]
"# ++ (if written then r#"
  axiom{R} \exists{R}(Val:SortKItem{}, \equals{SortKItem{}, R}(
    Val:SortKItem{}, inj{SortPebble{}, SortKItem{}}(From:SortPebble{})))
    [subsort{SortPebble{}, SortKItem{}}()]
"# else "") ++ "endmodule []"

#eval show IO Unit from do
  let base ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile "test/fixtures/kk-empty-module/definition.kore"))
  -- In both texts the no-junk sentence leaves room for the new image. Only the control writes
  -- the subsort axiom. Listing an image in a disjunction supplies no subsort witness.
  let arm ← IO.ofExcept (Kore.parsePattern
    r#"\exists{SortKItem{}}(Val:SortPebble{}, inj{SortPebble{}, SortKItem{}}(Val:SortPebble{}))"#)
  let coverage : Kore.Sentence → Kore.Sentence
    | s@(.axiom ax) => if (Parse.scanOr s).isSome && Parse.onlyAttr "constructor" ax.attributes then
        .axiom { ax with pattern := .or (KoreAML.srt "KItem") [arm, ax.pattern] }
      else s
    | s => s
  for written in [false, true] do
    let fragment ← IO.ofExcept (Kore.parseDefinition (additions written))
    let ss := fragment.modules.flatMap (·.sentences)
    let k := { base with
      modules := base.modules.modify (base.modules.length - 1) fun m =>
        { m with sentences := m.sentences.map coverage ++ ss } }
    let d ← IO.ofExcept ((Parse.parse k).mapError reprStr)
    let c := d.sem
    let Rs : List Spec.ReadingId := [.ctorNoConfusion, .functionalAttr, .ctorsForSort, .tokenDistinctElements]
    let Cs := [Spec.ConvReading.appliedRuleBlocks]
    let I := index (kgroups (groups Rs Cs k))
    let X := consIndex c
    let pair := ("Pebble", "KItem")
    let items := (Faithful.consItemsK c).filter fun it =>
      ["Cons-Fun", "Cons-Inj", "Cons-Dist"].contains it.rule &&
        (missingInjections [] it.pat).contains pair && own k c it.pat
    unless ["Cons-Fun", "Cons-Inj", "Cons-Dist"].all (fun r => items.any (·.rule == r)) do
      throw (IO.userError "fixture misses a constructor family")
    let missing := items.filter fun it => (witnessItemIdx I X k c it).isNone
    -- Even with the missing pair, its injection cannot be certified apart from itself.
    let impossible := KoreAML.Cons.distItem "KItem" (.inj "Pebble") (.inj "Pebble")
    let rows := classifyMissingCons k I X (impossible :: missing)
    unless rows.head?.map Prod.snd == some [] do throw (IO.userError "independent failure masked")
    if written then
      unless missing.isEmpty && rows.tail.isEmpty do throw (IO.userError "written pair failed to certify")
    else
      unless missing.length == items.length && rows.tail.length == items.length &&
          rows.tail.all (·.2 == [pair]) do throw (IO.userError s!"unexpected conditional rows: {rows.map (fun (it, ps) => (it.label, ps))}")
    unless tieCheck Rs Cs k c == written do
      let misses := (partsSound c).filterMap fun (part, its) =>
        (its.find? fun it => own k c it.pat && (witnessItemIdx I X k c it).isNone).map (part, ·.label)
      throw (IO.userError s!"unexpected tieCheck (written={written}), first missing items: {misses}")

end ConditionedConsTest
