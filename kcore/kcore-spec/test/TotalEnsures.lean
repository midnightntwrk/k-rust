import KcoreSpec.SpecConv

open KCore

/-- The kompiled declaration of f carries all three nullary semantic attributes.
The separate written functional sentence is retained in specFull even without readings. -/
private def totalEnsures (k : Kore.Definition) : Bool :=
  (Spec.symDecls k).any fun d =>
    d.name == "Lblf" && ["function", "functional", "total"].all (fun n =>
      d.attrs.any fun a => a.head.ident.name == n && a.sorts.isEmpty && a.args.isEmpty) &&
    d.params.isEmpty && d.args == [Spec.namedSort "SortInt"] && d.result == Spec.namedSort "SortInt" &&
    (Spec.keptAxioms k).any fun ad =>
      let v := Spec.evarK "Val" d.result
      let R := Kore.KSort.var Spec.sortR
      ad.ax.sortVars == [Spec.sortR] &&
      ad.ax.pattern == .exist R v (.equals d.result R (.var (.evar v)) (Spec.appD d (Spec.argVars "K" d.args)))

#eval show IO Unit from do
  let path := "test/fixtures/kk-t190-eq-ens-total/definition.kore"
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile path))
  unless totalEnsures k do
    throw (IO.userError "expected f's declaration and its written functional sentence")
