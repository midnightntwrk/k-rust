import KcoreSpec.Parse
import KcoreSpec.TieCheck

open KCore KCore.Faithful KCore.TieCheck

/-- Check the signature item through the same indexed witness search used by tiecount. -/
private def checkArity (fixture instanceName : String) (source : String) (checker : Checker) :
    IO Unit := do
  let path := s!"f2-examples/{fixture}.kompile.kore"
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile path))
  let .ok d := Parse.parse k | throw (IO.userError s!"reader refused {fixture}")
  let c := d.sem
  let some sig := (kernelSyms c).find? (fun s => c.symName s.name == instanceName)
    | throw (IO.userError s!"{fixture} has no instance {instanceName}")
  let it := symArityItem c sig
  let G := kgroups (groups [] [] k)
  let X := consIndex c
  unless own k c it.pat && itemOK G X k c it do
    throw (IO.userError s!"{fixture} did not certify the own item {it.label}")
  let w := witnessItem G X k c it
  unless w == some (source, checker) do
    throw (IO.userError s!"{fixture} {it.label}: expected {source}/{checker.name}, got {repr w}")
  unless (functionInstArity k c it == (checker == .functionInstArity)) &&
      (iteArity k c it == (checker == .iteArity)) do
    throw (IO.userError s!"{fixture} attributed {it.label} to the wrong declaration")

-- One and two sort parameters, then an instance with no equation or implementation.
#eval checkArity "rdr-ite-own-eq" "Lblite{Foo}" "spec" .functionInstArity
#eval checkArity "rdr-ite-two-eq" "Lblite{Foo,Foo}" "spec" .functionInstArity
#eval checkArity "rdr-ite-own" "Lblite{Foo}" "spec" .functionInstArity

-- The same name and one-sort signature with the conditional hook has registry provenance.
#eval checkArity "rdr-ite-own-hook" "Lblite{Foo}" "KEQUAL.ite" .iteArity
