/-
  An `[owise]` equation beside a `non-executable` one, read from K 7.1.337 kompile's KORE. Run from
  the package root: `lake env lean test/OwiseNonExecutable.lean`.
  - `f2-examples/owisene.kompile.kore` (`owisene.k`): `choose(a, Y) = Y`, `choose(b, Y) = Y`
    [non-executable], `choose(X, _) = X` [owise]. kompile's `[owise]` premise negates the first
    equation only. Both equations have rank 50 and restrict the rank-200 fallback.
  - with the `non-executable` attribute dropped: the premise is not kompile's form for the
    equations it stands beside (`exclusionShape`).
-/
import KcoreSpec.Account
import KcoreSpec.Faithful
import KcoreSpec.CollExec

set_option autoImplicit false

open KCore

/-- The text without any axiom's `non-executable` attribute. -/
def dropNonExec (k : Kore.Definition) : Kore.Definition :=
  let sent := fun (s : Kore.Sentence) => match s with
    | .axiom a => .axiom { a with attributes := a.attributes.filter (·.head.ident.name != "non-executable") }
    | s => s
  { k with modules := k.modules.dropLast ++
      (k.modules.getLast?.map fun m => [{ m with sentences := m.sentences.map sent }]).getD [] }

/-- The reader's verdict on the text at `path` (edited by `edit`). -/
def verdict (path : String) (edit : Kore.Definition → Kore.Definition := id) : IO String := do
  match Kore.parseDefinition (← IO.FS.readFile path) with
  | .error e => return s!"KORE read error {e}"
  | .ok k => return match Parse.parse (edit k) with
    | .ok _ => "read"
    | .error r => s!"{r.head}: {r.reason.name}"

/--
info: read
Lblchoose: exclusionShape
-/
#guard_msgs in
#eval show IO Unit from do
  IO.println (← verdict "f2-examples/owisene.kompile.kore")
  IO.println (← verdict "f2-examples/owisene.kompile.kore" dropNonExec)

/- On the fixture itself, both rank-50 clauses block the fallback and the executor
returns the non-executable equation's value at the distinguishing input. -/
#eval show IO Unit from do
  let k ← IO.ofExcept (← Kore.parseFile "f2-examples/owisenx.kompile.kore")
  let .ok d := Parse.parse k | throw (IO.userError "non-executable equation refused")
  let some f := d.sem.fns.find? (fun f => d.sem.symName f.label == "Lblchoose")
    | throw (IO.userError "missing choose")
  let [first, second, fallback] := f.clauses | throw (IO.userError "expected three clauses")
  unless (Faithful.lowerClauses f fallback).length == 2 && !first.aside && !second.aside do
    throw (IO.userError "fallback must exclude both rank-50 clauses")
  let ctor := fun (n : String) => d.sem.ctors.find? fun sig => d.sem.symName sig.name == n
  let some a := ctor "Lbla" | throw (IO.userError "missing a")
  let some b := ctor "Lblb" | throw (IO.userError "missing b")
  unless CExec.evalF d.sem 32 f.label [.ctor b.name [], .ctor a.name []] == some (some (.ctor a.name [])) do
    throw (IO.userError "expected choose(b,a) = a")
