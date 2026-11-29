import KcoreSpec.Parse

namespace KCore

/- Read the rules from each compiled t307 fixture. The first rule uses its
predicate as a guard, and each ordinary fallback keeps its unconditional premise. -/
#eval show IO Unit from do
  for form in ["top", "ceil", "floor", "exists", "forall", "implies", "not-pred"] do
    let k ← IO.ofExcept (← Kore.parseFile s!"f2-examples/e3-ml-req-{form}.kompile.kore")
    let .ok d := Parse.parse k | throw (IO.userError s!"predicate requires refused: {form}")
    let some r := d.sem.rules.find? (fun r => r.prio == 50) | throw (IO.userError form)
    let expectedGuard := match form, r.pre with
      | "top", .top => true
      | "ceil", .mem _ t u | "floor", .mem _ t u => Term.beq t u
      | "exists", .ex .. | "forall", .all .. | "implies", .implies .. | "not-pred", .not .. => true
      | _, _ => false
    unless r.req.isNone && expectedGuard do throw (IO.userError s!"wrong guard: {form}")
    unless (d.sem.rules.filter (·.prio == 60)).all (fun r => r.req.isNone && r.pre.isTop) do
      throw (IO.userError s!"wrong fallback: {form}")

/-- Extending a rule leaves its free variable at index zero and moves the local binder. -/
example : Parse.liftRuleBinders 1 3 (.ex Srt.int (.equals Srt.int (.var 0) (.var 1))) =
    .ex Srt.int (.equals Srt.int (.var 0) (.var 3)) := rfl

end KCore
