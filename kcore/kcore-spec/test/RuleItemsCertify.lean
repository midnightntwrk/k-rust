/-
  The forward tie certifies the rule items of kk:t105-concrete-rule (one rule, no competitor): its
  `rules` part has an own item and none uncertified, under tiecount's default readings. The text
  is still not accepted (its `colls` and `closure` parts are not certified); this pins the part
  that is, so that it cannot be lost silently.

  Run from the package root: `lake env lean -j1 test/RuleItemsCertify.lean`.

  Input: the entry's kompiled text, tracked raw at test/fixtures/kk-t105-concrete-rule/ and checked
  against krs/semantics/kore/kompiled.toml by test/fixtures/check-kk.sh (the catalogue holds an
  excerpt only).
  The counts are `TieCount.partJson`'s: the own items of a part (`TieCheck.own`) with no witness
  (`TieCheck.witnessItem`).
-/
import KcoreSpec.Parse
import KcoreSpec.TieCheck

open KCore KCore.TieCheck

namespace RuleItemsCertify

def entry : String := "t105-concrete-rule"

/-- The entry's kompiled text: the tracked raw kompile output (test/fixtures/check-kk.sh checks it
against krs/semantics/kore/kompiled.toml's `definition_kore_sha256`). -/
def kompiled : IO String :=
  IO.FS.readFile s!"test/fixtures/kk-{entry}/definition.kore"

/-- The own items of the `rules` part, and those of them with no witness. -/
def rulesCount : IO (Nat × Nat) := do
  let .ok k := Kore.parseDefinition (← kompiled) | throw (IO.userError "KORE read error")
  let .ok d := Parse.parse k | throw (IO.userError "the reader refuses the text")
  let c := d.sem
  let G := kgroups (groups [.ctorNoConfusion, .functionalAttr] [.appliedRuleBlocks, .kFreeSequences] k)
  let X := consIndex c
  let own := ((parts c).filter (·.1 == "rules")).flatMap fun p => p.2.filter fun it => own k c it.pat
  return (own.length, (own.filter fun it => (witnessItem G X k c it).isNone).length)

/-- info: rules: 1 own, 0 uncertified -/
#guard_msgs in
#eval do
  let (n, bad) ← rulesCount
  IO.println s!"rules: {n} own, {bad} uncertified"

end RuleItemsCertify
