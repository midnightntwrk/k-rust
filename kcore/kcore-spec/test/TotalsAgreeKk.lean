/-
  The `total` flag of kore.k's functions against its text as kompile wrote it
  (`examples/ref-kk/RefKk/definition.kore`), on the literals `kore` and `defn`: `totals_agree`,
  `AttrsAgree.totals kore defn.sem = true` (KcoreSpec/TieTotals.lean). The other texts the test files
  read are stated by test/constructs/totalsgen.py's files (test/TotalsAgreeGen*.lean), one kernel
  decision each; here the decision as written does not fit the 12G scope, whose cost is the instance
  rows over the semantics' names (`AttrsAgree.instDecls`). Run from the package root:
  `lake env lean test/TotalsAgreeKk.lean`.

  - `instDecls_nil`: no symbol name of the semantics ends with a closing brace (`namesR_all`, by
    ranges of 50 names), so the semantics has no instance of a sort-parametric declaration and the
    rows `totals` reads are the text's symbol declarations (`symDeclsAt_eq`).
  - `totals_eq`: `totals` is `List.all` of its row predicate (`totP`, the body of `totals` over the
    heads `hsK` of the text's functional sentences and the text's declarations) over the semantics'
    72 functions, decided by ranges (`totR_a`) joined by `tieAll_range`.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.TotalsAgreeKk

open KCore

kore_term kore from "examples/ref-kk/RefKk/definition.kore"
definition_of defn from "examples/ref-kk/RefKk/definition.kore"

/-! ## No instance of a sort-parametric declaration -/

theorem namesR_0 : (((defn.sem.symNames).drop 0).take 50).all (fun m => (AttrsAgree.instBase m).isNone) = true := by decide +kernel
theorem namesR_50 : (((defn.sem.symNames).drop 50).take 50).all (fun m => (AttrsAgree.instBase m).isNone) = true := by decide +kernel
theorem namesR_100 : (((defn.sem.symNames).drop 100).take 50).all (fun m => (AttrsAgree.instBase m).isNone) = true := by decide +kernel
theorem namesR_150 : (((defn.sem.symNames).drop 150).take 50).all (fun m => (AttrsAgree.instBase m).isNone) = true := by decide +kernel
theorem namesR_200 : (((defn.sem.symNames).drop 200).take 50).all (fun m => (AttrsAgree.instBase m).isNone) = true := by decide +kernel
theorem namesR_250 : (((defn.sem.symNames).drop 250).take 50).all (fun m => (AttrsAgree.instBase m).isNone) = true := by decide +kernel
theorem namesR_300 : (((defn.sem.symNames).drop 300).take 50).all (fun m => (AttrsAgree.instBase m).isNone) = true := by decide +kernel
theorem namesR_350 : ((defn.sem.symNames).drop 350).all (fun m => (AttrsAgree.instBase m).isNone) = true := by decide +kernel

theorem namesR_all : (defn.sem.symNames).all (fun m => (AttrsAgree.instBase m).isNone) = true :=
  tieAll_whole (p := fun m => (AttrsAgree.instBase m).isNone) <|
    tieAll_range (a := 0) (n := 50) namesR_0 <|
    tieAll_range (a := 50) (n := 50) namesR_50 <|
    tieAll_range (a := 100) (n := 50) namesR_100 <|
    tieAll_range (a := 150) (n := 50) namesR_150 <|
    tieAll_range (a := 200) (n := 50) namesR_200 <|
    tieAll_range (a := 250) (n := 50) namesR_250 <|
    tieAll_range (a := 300) (n := 50) namesR_300 <|
    namesR_350

/-- The semantics has no instance of a sort-parametric declaration of the text. -/
theorem instDecls_nil : AttrsAgree.instDecls kore defn.sem = [] := by
  unfold AttrsAgree.instDecls
  split
  · rfl
  · refine List.filterMap_eq_nil_iff.mpr fun m hm => ?_
    have h := List.all_eq_true.mp namesR_all m hm
    rw [Option.isNone_iff_eq_none] at h
    rw [h]; rfl

theorem symDeclsAt_eq : AttrsAgree.symDeclsAt kore defn.sem = AttrsAgree.symDecls kore := by
  unfold AttrsAgree.symDeclsAt; rw [instDecls_nil, List.append_nil]

/-! ## The row predicate of `totals` -/

/-- The heads of the text's functional sentences (`AttrsAgree.fnlHead`). -/
noncomputable def hsK : List String := (kore.axiomDecls.map (·.ax)).filterMap (AttrsAgree.fnlHead ·.pattern)

/-- `AttrsAgree.totals`' row, at the heads `hs` and the declarations `ds`. -/
def totP (hs : List String) (ds : List (String × List Kore.AppPattern)) (c : Semantics) (f : Fn) : Bool :=
  f.total == (hs.contains (c.symName f.label) ||
    ds.any fun (m, as) => m == c.symName f.label && (AttrsAgree.has as "total" || AttrsAgree.has as "functional"))

theorem totals_eq : AttrsAgree.totals kore defn.sem = defn.sem.fns.all (totP hsK (AttrsAgree.symDecls kore) defn.sem) := by
  unfold AttrsAgree.totals; rw [symDeclsAt_eq]; rfl

/-! ## The functions, by ranges of 24 -/

theorem totR_0 : ((defn.sem.fns.drop 0).take 24).all (totP hsK (AttrsAgree.symDecls kore) defn.sem) = true := by decide +kernel
theorem totR_24 : ((defn.sem.fns.drop 24).take 24).all (totP hsK (AttrsAgree.symDecls kore) defn.sem) = true := by decide +kernel
theorem totR_48 : (defn.sem.fns.drop 48).all (totP hsK (AttrsAgree.symDecls kore) defn.sem) = true := by decide +kernel

theorem totR_all : defn.sem.fns.all (totP hsK (AttrsAgree.symDecls kore) defn.sem) = true :=
  tieAll_whole (p := totP hsK (AttrsAgree.symDecls kore) defn.sem) <|
    tieAll_range (a := 0) (n := 24) totR_0 <|
    tieAll_range (a := 24) (n := 24) totR_24 <|
    totR_48

/-- **The `total` flag of kore.k's functions is what its text declares** (`AttrsAgree.totals`). -/
theorem totals_agree : AttrsAgree.totals kore defn.sem = true := totals_eq.trans totR_all

end KCore.TotalsAgreeKk

#check @KCore.TotalsAgreeKk.totals_agree
#axioms_here
