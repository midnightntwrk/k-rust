/-
  KCore, checked layer: name tests of the tie's decisions read on the names' codes, the codes of
  the registry's names being the numerals computed once (`regSymCodesCD`, CoreDecide.lean).

  A kernel decision that compares a string with the names of Γ's symbols reads every byte of every
  name it compares, and a decision over a text's sentences or declarations compares each of their
  names with all of them; it keeps every reduction until it ends. Read on codes, each name of the
  registry is a numeral already, each of the definition's own names is encoded once
  (`symCodesCD c`), and a comparison is one of numbers.

  - `symCodesOf_regCD`: the code of the name of each entry of `kernelSyms c` (`symCodesOf`,
    TieCodes.lean) is the entry of `symCodesCD c` at its symbol's number.
  - `gammaHasHead_regCD`: `gammaHasHead c` read on those codes (`gammaHasHead_coded`), where none
    of them holds the byte of `{`.
  - `anySymName_regCD`: whether an entry of `kernelSyms c` is named `n`, on those codes.
  - `symNamesContains_regCD`: whether `n` is the name of a numbered symbol, on `symCodesCD c`.

  Each is an equation of Booleans or of functions, so a decision rewritten by it proves the
  statement it was stated for.
-/
import KcoreSpec.TieCodes
import KcoreSpec.CoreDecide

set_option autoImplicit false

namespace KCore

open Faithful KoreAML.Distinct

/-- The codes of Γ's symbols' names, each read in `symCodesCD c` at its symbol's number. -/
theorem Faithful.symCodesOf_regCD (c : Semantics) :
    symCodesOf c = (kernelSyms c).map fun k => (symCodesCD c).getD k.name 1 :=
  List.map_congr_left fun k _ => strCode_symName_getD (symCodesCD_eq c) k.name

/-- `gammaHasHead c` on the codes of `symCodesOf_regCD`, where none holds the byte of `{`. -/
theorem gammaHasHead_regCD {c : Semantics}
    (hno : ((kernelSyms c).map fun k => (symCodesCD c).getD k.name 1).all (fun x => !instCoded x) = true) :
    gammaHasHead c = hasHeadCoded ((kernelSyms c).map fun k => (symCodesCD c).getD k.name 1) (injCodesOf c) :=
  gammaHasHead_coded (symCodesOf_regCD c) rfl hno

/-- Whether an entry of `kernelSyms c` is named `n`, on the codes (`strCode_inj`). -/
theorem anySymName_regCD (c : Semantics) (n : String) :
    (kernelSyms c).any (fun k => c.symName k.name == n) =
      ((kernelSyms c).map fun k => (symCodesCD c).getD k.name 1).contains (strCode n) := by
  rw [← symCodesOf_regCD]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.contains_iff_mem]
  unfold symCodesOf
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, he⟩; exact ⟨k, hk, by rw [beq_iff_eq.mp he]⟩
  · rintro ⟨k, hk, he⟩; exact ⟨k, hk, beq_iff_eq.mpr (strCode_inj he)⟩

/-- Whether `n` is the name of a numbered symbol (the registry's or the definition's own), on the
codes (`strCode_inj`). -/
theorem symNamesContains_regCD (c : Semantics) (n : String) :
    (regSymNames ++ c.symNames).contains n = (symCodesCD c).contains (strCode n) := by
  rw [← symCodesCD_eq c]
  unfold allSymNames
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · intro h; exact ⟨n, h, rfl⟩
  · rintro ⟨m, hm, he⟩; rwa [← strCode_inj he]

end KCore
