import KcoreSpec.RegistryIteArity
import KcoreSpec.Account

set_option autoImplicit false

namespace KCore.RegistryIteTest

open Faithful

private def instanceSig : CtorSig := RegistryIte.signature nRegSyms nRegSorts

private def model (impl : Option Sym) : Semantics :=
  { lib := {}, sortNames := ["Branch"], symNames := ["Lblpick{Branch}"], userSorts := [nRegSorts]
    ctors := [], fns := [], userSubsorts := [], pgmSort := Srt.k, rules := []
    params := [{ sig := instanceSig, impl }] }

private def certificate (hookName args : String) (impl : Option Sym) (s := nRegSorts) : Option Bool := do
  let keyword := if hookName.isEmpty then "symbol" else "hooked-symbol"
  let attrs := if hookName.isEmpty then "[]" else "[hook{}(\"" ++ hookName ++ "\")]"
  let k ← (Kore.parseDefinition ("[]\nmodule CONDITIONAL\n" ++
    "hooked-sort SortBool{} [hook{}(\"BOOL.Bool\")]\nsort SortBranch{} []\n" ++
    keyword ++ " Lblpick{S}(" ++ args ++ ") : S " ++ attrs ++ "\nendmodule []")).toOption
  let c := model impl
  pure (TieCheck.iteArity k c (symArityItem c (RegistryIte.signature nRegSyms s)))

private def branchArgs := "SortBool{}, S, S"

-- A fresh head and a user carrier with the declared family.
#guard certificate "KEQUAL.ite" branchArgs (some kIte) == some true
-- Each mismatch must be rejected on a successfully parsed declaration.
#guard certificate "" branchArgs (some kIte) == some false
#guard certificate "BOOL.and" branchArgs (some kIte) == some false
#guard certificate "KEQUAL.ite" "S, SortBool{}, S" (some kIte) == some false
#guard certificate "KEQUAL.ite" branchArgs none == some false
#guard certificate "KEQUAL.ite" branchArgs (some kIte) Srt.bool == some false

-- The sorted family is the only registry arity for the conditional.
#guard (lookupSig hookSigs kIte).isNone

-- Read and account for a fresh hook name under either declaration keyword.
#eval show IO Unit from do
  let source ← IO.FS.readFile "f2-examples/rdr-ite-own-hook.kompile.kore"
  let renamed := source.replace "Lblite" "Lblchoose"
  for text in [renamed, renamed.replace "hooked-symbol Lblchoose" "symbol Lblchoose"] do
    let .ok k := Kore.parseDefinition text | throw (IO.userError "invalid fixture")
    let .ok d := Parse.parse k | throw (IO.userError "conditional declaration refused")
    let some p := d.sem.params.find? (fun p => d.sem.symName p.sig.name == "Lblchoose{Foo}")
      | throw (IO.userError "missing Foo instance")
    unless p.impl == some kIte && TieCheck.iteArity k d.sem (symArityItem d.sem p.sig) do
      throw (IO.userError "uncertified Foo instance")
    unless (Parse.unconsumed k d).isEmpty do throw (IO.userError "unaccounted sentence")

-- The library's equations mention Int and K even in the absence of an executable use.
#eval show IO Unit from do
  let .ok k := Kore.parseDefinition (← IO.FS.readFile "f2-examples/silentflt.kompile.kore")
    | throw (IO.userError "invalid fixture")
  let .ok d := Parse.parse k | throw (IO.userError "conditional declaration refused")
  for s in [Srt.int, Srt.k] do
    let name := Parse.iteName (d.sem.sortName s)
    let some p := d.sem.params.find? (fun p => d.sem.symName p.sig.name == name)
      | throw (IO.userError s!"missing {name}")
    unless p.sig.result == s && TieCheck.iteArity k d.sem (symArityItem d.sem p.sig) do
      throw (IO.userError s!"uncertified {name}")

end KCore.RegistryIteTest
