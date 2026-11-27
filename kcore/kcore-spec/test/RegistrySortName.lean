/-
  A user sort named like a library sort whose module the text does not import, read from K
  7.1.337 kompile's KORE. Run from the package root: `lake env lean test/RegistrySortName.lean`.
  - `f2-examples/rsn.kompile.kore` (`rsn.k`): `syntax Bytes ::= ".Bytes"` with INT imported and
    BYTES not. The plain sort declaration allocates an own sort named Bytes.
  - the same text with every name holding `Bytes` renamed to `Bytez` (the sort, its constructor,
    predicate and projection): read.
-/
import KcoreSpec

set_option autoImplicit false

open KCore

/-- The reader's verdict on the text at `path`, its text edited by `edit` first. -/
def verdict (path name : String) (edit : String → String := id) : IO String := do
  match Kore.parseDefinition (edit (← IO.FS.readFile path)) with
  | .error e => return s!"KORE read error {e}"
  | .ok k => return match Parse.parse k with
    | .ok d => if d.sem.sortNames.contains name then "read as own" else "own sort missing"
    | .error r => s!"{r.head}: {r.reason.name} {r.detail}"

/--
info: read as own
read as own
-/
#guard_msgs in
#eval show IO Unit from do
  IO.println (← verdict "f2-examples/rsn.kompile.kore" "Bytes")
  IO.println (← verdict "f2-examples/rsn.kompile.kore" "Bytez" fun t => t.replace "Bytes" "Bytez")
