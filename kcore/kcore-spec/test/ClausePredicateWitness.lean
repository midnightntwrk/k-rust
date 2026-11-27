import KcoreSpec.ClausePredicateWitness

open KCore

namespace ClausePredicateWitnessTest

private def constant : Sym := nRegSyms + 1
private def predSym : Sym := nRegSyms + 2

private def accepts : Clause :=
  { vars := [], pats := [.app constant []], req := none, rhs := .dv Srt.bool (.bool true), ens := none }

private def rejects (prio : Nat) : Clause :=
  { vars := [nRegSorts], pats := [.var 0], req := none, rhs := .dv Srt.bool (.bool false), ens := none, prio }

private def sem (rows : List Clause) : Semantics :=
  { lib := {}, sortNames := ["S"], symNames := ["isS", "constant", "predicate"],
    userSorts := [nRegSorts], ctors := [⟨constant, [], nRegSorts⟩],
    fns := [⟨predSym, [nRegSorts], Srt.bool, rows, true⟩], userSubsorts := [], pgmSort := Srt.k, rules := [] }

private def guarded : Clause :=
  { vars := [nRegSorts], pats := [], req := some (.app predSym [.var 0]),
    rhs := .dv Srt.bool (.bool true), ens := none }

/-- The constructor case blocks a lower-priority fallback even when the fallback is listed first. -/
example : guarded.Witnessed (sem [rejects 200, accepts]) :=
  Clause.witnessed_of_hasPredicateWitness (by decide +kernel)

/-- A conflicting result at the same or an earlier priority prevents the certificate. -/
example : guarded.hasPredicateWitness (sem [accepts, rejects 50]) = false ∧
    guarded.hasPredicateWitness (sem [rejects 40, accepts]) = false := by decide +kernel

/-- An aside constructor case cannot block a later fallback. -/
example : guarded.hasPredicateWitness (sem [{ accepts with aside := true }, rejects 200]) = false := by
  decide +kernel

end ClausePredicateWitnessTest
