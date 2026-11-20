/-
  `nearest?` at a format with `p ≥ 2` and `e ≥ 2` is the rounding to the nearest datum, a tie to
  the even significand (KcoreSpec/FloatNearest.lean): the two statements, their axioms, and their
  instances at binary32 `(24, 8)` and binary64 `(53, 11)`. Run from the package root:
  `lake env lean test/FloatNearest.lean`.
-/
import KcoreSpec.FloatNearest

open KCore.KFloat Float.Model

namespace KCore.FloatNearestTest

/-- info: 'KCore.KFloat.nearest?_eq_tn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nearest?_eq_tn
/-- info: 'KCore.KFloat.nearest?_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nearest?_nearest
/-- info: 'KCore.KFloat.held?_eq_tn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms held?_eq_tn

theorem spec32 : spec? 24 8 = some Format.binary32 := rfl
theorem spec64 : spec? 53 11 = some Format.binary64 := by
  simp [spec?]

/-! ## The equality at the two named formats -/

example (a q : Int) : nearest? Format.binary32 a q = tnNearest? 24 8 a q := nearest?_eq_tn spec32 a q
example (a q : Int) : nearest? Format.binary64 a q = tnNearest? 53 11 a q := nearest?_eq_tn spec64 a q
example : held? Format.binary32 = tnHeld? 24 8 := held?_eq_tn spec32
example : sum? Format.binary64 = sumBy (tnNearest? 53 11) := by
  rw [sum?_eq_sumBy, show nearest? Format.binary64 = tnNearest? 53 11 from
    funext fun a => funext fun q => nearest?_eq_tn spec64 a q]

/-! ## A result is a datum of the format, none nearer, even at a tie -/

/-- At binary32 a result of `nearest?` is a finite datum of the format with the sign of `a`, and
positive zero (0 units) is not nearer `a·2^q` than it. -/
example {a q : Int} {u : UnpackedFloat} (h : nearest? Format.binary32 a q = some u) :
    ∃ m q' hm, u = .finite (tnSign a) m q' hm ∧ Datum Format.binary32 u ∧
      tnGap (a.natAbs * 2 ^ q.toNat * 2 ^ shift 24 8)
          (m * 2 ^ (q' + (shift 24 8 : Int)).toNat * 2 ^ (-q).toNat) ≤
        tnGap (a.natAbs * 2 ^ q.toNat * 2 ^ shift 24 8) (0 * 2 ^ (-q).toNat) := by
  obtain ⟨m, q', hm, rfl, hd, hn⟩ := nearest?_nearest spec32 h
  exact ⟨m, q', hm, rfl, hd, (hn (.zero .positive) 0 trivial rfl).1⟩

/-- `1 + 2^(−24)` is halfway between the binary32 data `1` and `1 + 2^(−23)`; the thin rounding
gives `2^23·2^(−23)`, of even significand, and so does `nearest?`. -/
example : (nearest? Format.binary32 (2 ^ 24 + 1) (-24)).bind exact = some (8388608, -23) := by
  rw [nearest?_eq_tn spec32]; decide +kernel
/-- `1 + 3·2^(−24)` is halfway between `1 + 2^(−23)` and `1 + 2^(−22)`: the even significand is
`2^23 + 2`. -/
example : (nearest? Format.binary32 (2 ^ 24 + 3) (-24)).bind exact = some (8388610, -23) := by
  rw [nearest?_eq_tn spec32]; decide +kernel
/-- The same two ties at binary64, `1 + 2^(−53)` and `1 + 3·2^(−53)`. -/
example : (nearest? Format.binary64 (2 ^ 53 + 1) (-53)).bind exact = some (4503599627370496, -52) ∧
    (nearest? Format.binary64 (2 ^ 53 + 3) (-53)).bind exact = some (4503599627370498, -52) := by
  rw [nearest?_eq_tn spec64, nearest?_eq_tn spec64]; decide +kernel

end KCore.FloatNearestTest
