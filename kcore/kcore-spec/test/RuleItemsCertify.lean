/-
  The forward tie certifies the rule items of kk:t105-concrete-rule (one rule, no competitor): its
  `rules` part has an own item and none uncertified, under tiecount's default readings. The text
  is still not accepted (its `colls` and `closure` parts are not certified); this pins the part
  that is, so that it cannot be lost silently.

  Run from the package root: `lake env lean -j1 test/RuleItemsCertify.lean`.

  Inputs: the entry's `evidence.json` (the sha256 of its `.k`), and the entry's kompiled text in
  the KK cache, `$KCORE_KK_KOMPILED` or `/artifacts/kk-kompiled/k-7.1.337-4a46d1231473`: the
  directory whose `meta.json` names the entry with that sha256. The catalogue holds an excerpt of
  the text only (`kore.txt`), so the cache is read, tied to the catalogue by the `.k`'s sha256.
  The counts are `TieCount.partJson`'s: the own items of a part (`TieCheck.own`) with no witness
  (`TieCheck.witnessItem`).
-/
import KcoreSpec.Parse
import KcoreSpec.TieCheck
import Lean.Data.Json

open Lean KCore KCore.TieCheck

namespace RuleItemsCertify

def entry : String := "t105-concrete-rule"

def str (j : Json) (path : List String) : Option String :=
  (path.foldlM (fun (j : Json) k => (j.getObjVal? k).toOption) j).bind fun j => j.getStr?.toOption

def readJson (path : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- The entry's kompiled text in the cache. -/
def kompiled : IO String := do
  let ev ← readJson s!"../../krs/semantics/kore/texts/{entry}/evidence.json"
  let some sha := str ev ["inputs", s!"{entry}.k"] | throw (IO.userError "evidence.json names no .k")
  let dir := (← IO.getEnv "KCORE_KK_KOMPILED").getD "/artifacts/kk-kompiled/k-7.1.337-4a46d1231473"
  for d in ← System.FilePath.readDir dir do
    let mf := d.path / "meta.json"
    if ← mf.pathExists then
      let m ← readJson mf.toString
      if str m ["entry"] == some s!"texts/{entry}" then
        let shas := ((m.getObjVal? "file_sha256").toOption.bind (·.getArr?.toOption)).getD #[]
        if shas.any (·.getStr?.toOption == some sha) then
          return ← IO.FS.readFile (d.path / "definition.kore")
  throw (IO.userError s!"{dir}: no kompiled text of {entry} at .k sha256 {sha}")

/-- The own items of the `rules` part, and those of them with no witness. -/
def rulesCount : IO (Nat × Nat) := do
  let .ok k := Kore.parseDefinition (← kompiled) | throw (IO.userError "KORE read error")
  let .ok d := Parse.parse k | throw (IO.userError "the reader refuses the text")
  let c := d.sem
  let G := kgroups (groups [.ctorNoConfusion, .functionalAttr] [.appliedRuleBlocks, .kFreeSequences] k)
  let X := consIndex c
  let own := ((parts c).filter (·.1 == "rules")).flatMap fun p => p.2.filter fun it => own k c it.pat
  return (own.length, (own.filter fun it => (witnessItem G X it).isNone).length)

/-- info: rules: 1 own, 0 uncertified -/
#guard_msgs in
#eval do
  let (n, bad) ← rulesCount
  IO.println s!"rules: {n} own, {bad} uncertified"

end RuleItemsCertify
