/-
  The converse for Γ's signature (C14, layer 1) on kore.k's text as kompile wrote it
  (`examples/ref-kk/RefKk/definition.kore`), on the literals `kore` and `defn`. Nothing here reads
  `Parse.parse` or `emit`. Run from the package root: `lake env lean test/TieKkSig.lean`.

  - `sig_origin`: each of the 384 items of `sigItems c` is the item of a declaration of the text
    (`Theory.ofDefinition kore`'s signature, 453 items), or is about a registry name the text does
    not declare at that shape (`surplusItem`).

  Decided by ranges of the items (`sig_a`), each its own kernel decision, joined by
  `tieAll_range`; a surplus item is counted twice a declared one (`surplusItem` searches the
  registry), and a range costs at most 25 (kk/tie-data.py writes the ranges from the text). Items
  9 to 10, 13 to 17, 22 to 30, 303 to 327, 352 to 380 are surplus; the other 314 are declared.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.TieKk

open KCore ML Faithful KoreAML

kore_term kore from "examples/ref-kk/RefKk/definition.kore"
definition_of defn from "examples/ref-kk/RefKk/definition.kore"

noncomputable abbrev c : Semantics := defn.sem

/-- The item of Γ's signature is a declaration's item of the text, or a surplus one. -/
noncomputable def sigFrom (it : Item) : Bool :=
  (Theory.ofDefinition kore).signature.any (·.pat == it.pat) || surplusItem kore it

-- kk/tie-data.py: BEGIN ranges
theorem sig_0 : (((sigItems c).drop 0).take 18).all sigFrom = true := by decide +kernel
theorem sig_18 : (((sigItems c).drop 18).take 16).all sigFrom = true := by decide +kernel
theorem sig_34 : (((sigItems c).drop 34).take 25).all sigFrom = true := by decide +kernel
theorem sig_59 : (((sigItems c).drop 59).take 25).all sigFrom = true := by decide +kernel
theorem sig_84 : (((sigItems c).drop 84).take 25).all sigFrom = true := by decide +kernel
theorem sig_109 : (((sigItems c).drop 109).take 25).all sigFrom = true := by decide +kernel
theorem sig_134 : (((sigItems c).drop 134).take 25).all sigFrom = true := by decide +kernel
theorem sig_159 : (((sigItems c).drop 159).take 25).all sigFrom = true := by decide +kernel
theorem sig_184 : (((sigItems c).drop 184).take 25).all sigFrom = true := by decide +kernel
theorem sig_209 : (((sigItems c).drop 209).take 25).all sigFrom = true := by decide +kernel
theorem sig_234 : (((sigItems c).drop 234).take 25).all sigFrom = true := by decide +kernel
theorem sig_259 : (((sigItems c).drop 259).take 25).all sigFrom = true := by decide +kernel
theorem sig_284 : (((sigItems c).drop 284).take 22).all sigFrom = true := by decide +kernel
theorem sig_306 : (((sigItems c).drop 306).take 12).all sigFrom = true := by decide +kernel
theorem sig_318 : (((sigItems c).drop 318).take 15).all sigFrom = true := by decide +kernel
theorem sig_333 : (((sigItems c).drop 333).take 22).all sigFrom = true := by decide +kernel
theorem sig_355 : (((sigItems c).drop 355).take 12).all sigFrom = true := by decide +kernel
theorem sig_367 : (((sigItems c).drop 367).take 12).all sigFrom = true := by decide +kernel
theorem sig_379 : ((sigItems c).drop 379).all sigFrom = true := by decide +kernel
-- kk/tie-data.py: END ranges

/-- **Every item of Γ's signature has its origin**: it is the item of a declaration of the text,
or it states the sort constant of a registry sort or the arity of an interpreted hooked symbol
that the text does not declare at that shape. -/
theorem sig_origin : (sigItems c).all (fun it =>
    (Theory.ofDefinition kore).signature.any (·.pat == it.pat) || surplusItem kore it) = true :=
  tieAll_whole (p := sigFrom) <|
-- kk/tie-data.py: BEGIN chain
    tieAll_range (a := 0) (n := 18) sig_0 <|
    tieAll_range (a := 18) (n := 16) sig_18 <|
    tieAll_range (a := 34) (n := 25) sig_34 <|
    tieAll_range (a := 59) (n := 25) sig_59 <|
    tieAll_range (a := 84) (n := 25) sig_84 <|
    tieAll_range (a := 109) (n := 25) sig_109 <|
    tieAll_range (a := 134) (n := 25) sig_134 <|
    tieAll_range (a := 159) (n := 25) sig_159 <|
    tieAll_range (a := 184) (n := 25) sig_184 <|
    tieAll_range (a := 209) (n := 25) sig_209 <|
    tieAll_range (a := 234) (n := 25) sig_234 <|
    tieAll_range (a := 259) (n := 25) sig_259 <|
    tieAll_range (a := 284) (n := 22) sig_284 <|
    tieAll_range (a := 306) (n := 12) sig_306 <|
    tieAll_range (a := 318) (n := 15) sig_318 <|
    tieAll_range (a := 333) (n := 22) sig_333 <|
    tieAll_range (a := 355) (n := 12) sig_355 <|
    tieAll_range (a := 367) (n := 12) sig_367 <|
    sig_379
-- kk/tie-data.py: END chain

-- kk/tie-data.py: BEGIN sizes
/-- The counts: Γ's signature has 384 items, the text's 453. -/
theorem sig_sizes : (sigItems c).length = 384 ∧ (Theory.ofDefinition kore).signature.length = 453 := by
  decide +kernel
-- kk/tie-data.py: END sizes

end KCore.TieKk

#check @KCore.TieKk.sig_origin
#print axioms KCore.TieKk.sig_origin
