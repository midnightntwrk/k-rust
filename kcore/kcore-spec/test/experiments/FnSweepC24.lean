import KcoreSpec.Parse
import KcoreSpec.FnResultConflict

/-! Run with `lake env lean -j1 --run test/experiments/FnSweepC24.lean FIXED [HISTORICAL]`.
The inputs are c24's registry definitions after and before the repair. -/

open KCore

namespace FnSweepC24

def twoKeys (a b : GroundTerm) : GroundTerm :=
  .map Srt.map [(kint 1, a), (kint 2, b)]

def maps : List GroundTerm := Id.run do
  let values := ([-1, 0, 1, 10, 14, 15, 16, 17, 20] : List Int).map kint ++
    [.inj Srt.bool Srt.kitem (bool true)]
  return [.map Srt.map []] ++ (values.map fun v => .map Srt.map [(kint 1, v)]) ++
    values.flatMap (fun v => values.map (twoKeys v))

def check (file : String) (historical : Bool) : IO Unit := do
  let .ok k := Kore.parseDefinition (← IO.FS.readFile file) | throw (IO.userError "KORE parse failed")
  let .ok d := Parse.parse k | throw (IO.userError "KCore reader refused the definition")
  let c := d.sem
  unless CExec.execReady c do throw (IO.userError "missing premise of not_fnDet_of_conflictAt")
  let find (name sort : String) : IO Fn := do
    let label := "Lbl" ++ name ++ "'LParUndsRParUnds'CASE-SYNTAX'Unds'" ++ sort ++ "'Unds'Map"
    let some fn := c.fns.find? (fun f => c.symName f.label == label && f.args == [Srt.map])
      | throw (IO.userError s!"missing unary {name}(Map)")
    return fn
  let guarded ← if historical then find "keyOfBig" "Int" else find "hasBig" "Bool"
  let total ← find "total" "Int"
  let fuel := 64
  let witness := twoKeys (kint 16) (kint 16)
  let runMap := twoKeys (kint 10) (kint 20)
  for m in maps do
    unless c.sortOf m == some Srt.map do throw (IO.userError s!"ill-sorted map {repr m}")
    if (CExec.conflictAt? c fuel total.label [m]).isSome then
      throw (IO.userError s!"total conflict at {repr m}")
    let hit := CExec.conflictAt? c fuel guarded.label [m]
    if historical then
      let expected := match m with
        | .map _ [(_, a), (_, b)] =>
          (asKInt a).any (· > 15) && (asKInt b).any (· > 15)
        | _ => false
      unless hit.isSome == expected do throw (IO.userError s!"unexpected keyOfBig verdict at {repr m}")
      if let some (x, y) := hit then
        unless [x,y].contains (some (int 1)) && [x,y].contains (some (int 2)) do
          throw (IO.userError s!"expected keys 1 and 2 at {repr m}")
    else if hit.isSome then
      throw (IO.userError s!"hasBig conflict at {repr m}")
  unless CExec.unblockedResults c fuel total.label [witness] == [some (int 32), some (int 32)] do
    throw (IO.userError "expected total = 32 at both matches")
  unless historical || CExec.unblockedResults c fuel guarded.label [witness] == [some (bool true), some (bool true)] do
    throw (IO.userError "expected hasBig = true at both matches")
  let atRun := if historical then int 2 else bool true
  unless CExec.evalF c fuel guarded.label [runMap] == some (some atRun) &&
      CExec.evalF c fuel total.label [runMap] == some (some (int 30)) do
    throw (IO.userError "unexpected result at the program's map")
  IO.println s!"{if historical then "keyOfBig" else "hasBig"} and total passed on {maps.length} maps"

end FnSweepC24

def main : List String → IO Unit
  | [fixed] => FnSweepC24.check fixed false
  | [fixed, historical] => FnSweepC24.check fixed false *> FnSweepC24.check historical true
  | _ => throw (IO.userError "expected FIXED [HISTORICAL]")
