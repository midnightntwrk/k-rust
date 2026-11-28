import KcoreSpec.Parse
import KcoreSpec.OvlMeet

open KCore

/-- Recover the overload signatures and subsorts before later reader checks can refuse the text
for an unrelated reason. Also collect the signatures of written overloads read as function clauses. -/
private def familyData (m : Kore.Module) (edges : List (String × String)) :
    Parse.Rd (Semantics × List OvlSig) := do
  let S := Parse.scan m.sentences
  let E ← Parse.envOf m S
  let sp ← (Parse.prodSyms S E).mapM (Parse.symProd E S.eqs)
  let c ← Parse.coreBase S E (Parse.prodsOf S E sp) []
  let written ← (edges.map Prod.fst).eraseDups.mapM fun f => do
    let d ← Parse.need (S.syms.find? (·.symbol.ident.ident.name == f)) .overloadForm f
    let gs := (edges.filter (·.1 == f)).map Prod.snd
    return ⟨⟨← E.N.symE f, ← d.sorts.mapM E.N.sortE, ← E.N.sortE d.sort⟩, ← gs.mapM E.N.symE⟩
  return (c, written)

/-- Inspect every input's overload attributes, including on texts refused elsewhere. The written
count also includes function-headed equations which the reader handles as clauses. -/
def main (paths : List String) : IO Unit := do
  let mut written := 0
  let mut families := 0
  let mut failed := 0
  for path in paths do
    let .ok k := Kore.parseDefinition (← IO.FS.readFile path)
      | throw (IO.userError s!"{path}: KORE parse failed")
    let edges := k.sentencesFlat.filterMap fun s => match s with
      | .axiom a => Parse.overloadSyms? a.attributes
      | _ => none
    unless edges.isEmpty do
      let some m := k.modules.getLast? | throw (IO.userError s!"{path}: missing module")
      match familyData m edges with
      | .error r => throw (IO.userError s!"{path}: overloads {edges}, {repr r.reason} ({r.detail})")
      | .ok (c, os) =>
        let bad := c.ovlFamilies.filter (!c.ovlMeetClosed ·)
        let allWritten := { c with ovls := os }
        unless os.all (fun o => (allWritten.ovlOver o).length == o.over.length) do
          throw (IO.userError s!"{path}: unresolved overload target")
        written := written + 1
        if !c.ovls.isEmpty then families := families + 1
        if !bad.isEmpty then failed := failed + 1
        IO.println s!"{path} written={os.map (c.symName ·.sig.name)} semantics={c.ovls.map (c.symName ·.sig.name)} failed={bad.map fun f => f.map (c.symName ·.name)} written_meet_closed={allWritten.ovlFamilies.all (c.ovlMeetClosed ·)}"
  IO.println s!"texts={paths.length} written={written} with_semantics_family={families} failed={failed}"
