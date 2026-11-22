/-
  `quotNearest?` (the rounding `quot?` keeps where exact) and `ofDecimal?` at a format with `p ≥ 2` and `e ≥ 2` round to the nearest datum, a tie to
  the even significand, and `sqrt?` gives the exact root, a datum of the format
  (KcoreSpec/FloatRoundRest.lean): the statements, their axioms, and their instances at binary32
  `(24, 8)` and binary64 `(53, 11)`. Run from the package root:
  `lake env lean test/FloatRoundRest.lean`.
-/
import KcoreSpec.FloatRoundRest

open KCore.KFloat Float.Model Float.Model.UnpackedFloat

namespace KCore.FloatRoundRestTest

/-- info: 'KCore.KFloat.quot?_eq_tn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quot?_eq_tn
/-- info: 'KCore.KFloat.quot?_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quot?_nearest
/-- info: 'KCore.KFloat.ofDecimal?_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofDecimal?_nearest
/-- info: 'KCore.KFloat.sqrt?_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sqrt?_nearest
/-- info: 'KCore.KFloat.frr_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frr_div

theorem spec32 : spec? 24 8 = some Format.binary32 := rfl
theorem spec64 : spec? 53 11 = some Format.binary64 := by
  simp [spec?]

/-- The format of one more bit that `Parse.floatLit?` gives `ofDecimal?` at binary32. -/
abbrev b32' : Format := ⟨24, by decide, 8, by decide⟩
/-- The same at binary64. -/
abbrev b64' : Format := ⟨53, by decide, 11, by decide⟩

/-! ## Division -/

example (u v : UnpackedFloat) : quot? Format.binary32 u v = tnQuot? 24 8 u v := quot?_eq_tn spec32 u v
example (u v : UnpackedFloat) : quot? Format.binary64 u v = tnQuot? 53 11 u v := quot?_eq_tn spec64 u v

/-- At binary64 a result of `quot?` at two finite data is a finite datum of the format, and
positive zero (0 units) is not nearer the quotient than it. -/
example {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂} {r : UnpackedFloat}
    (h : quot? Format.binary64 (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) = some r) :
    ∃ m q hm, Datum Format.binary64 (.finite (if decide (s₁.apply (m₁ : Int) < 0) ==
        decide (s₂.apply (m₂ : Int) < 0) then .positive else .negative) m q hm) ∧
      tnGap ((s₁.apply (m₁ : Int)).natAbs * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ shift 53 11)
          (m * 2 ^ (q + (shift 53 11 : Int)).toNat * ((s₂.apply (m₂ : Int)).natAbs * 2 ^ (e₂ - min e₁ e₂).toNat)) ≤
        tnGap ((s₁.apply (m₁ : Int)).natAbs * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ shift 53 11)
          (0 * ((s₂.apply (m₂ : Int)).natAbs * 2 ^ (e₂ - min e₁ e₂).toNat)) := by
  obtain ⟨m, q, hm, rfl, hd, hn⟩ := quot?_nearest spec64 rfl rfl h
  exact ⟨m, q, hm, hd, (hn (.zero .positive) 0 trivial rfl).1⟩

/-- The rounded quotient `1 / 3` at binary32 is `11184811·2^(−25)`, the datum nearest `0.333…`. -/
example : (quotNearest? Format.binary32 (.finite .positive 1 0 (by decide))
    (.finite .positive 3 0 (by decide))).bind exact = some (11184811, -25) := by
  rw [quotNearest?_eq_tn spec32]; decide +kernel
/-- `3·2^(−149) / 2` is halfway between the binary32 data `2^(−149)` and `2·2^(−149)`: the even
significand is 2. -/
example : (quotNearest? Format.binary32 (.finite .positive 3 (-149) (by decide))
    (.finite .positive 1 1 (by decide))).bind exact = some (2, -149) := by
  rw [quotNearest?_eq_tn spec32]; decide +kernel
/-- `5·2^(−149) / 2` is halfway between `2·2^(−149)` and `3·2^(−149)`: the even significand is 2. -/
example : (quotNearest? Format.binary32 (.finite .positive 5 (-149) (by decide))
    (.finite .negative 1 1 (by decide))).bind exact = some (-2, -149) := by
  rw [quotNearest?_eq_tn spec32]; decide +kernel
/-- The same two ties at binary64, `3·2^(−1074) / 2` and `5·2^(−1074) / 2`. -/
example : (quotNearest? Format.binary64 (.finite .positive 3 (-1074) (by decide))
      (.finite .positive 1 1 (by decide))).bind exact = some (2, -1074) ∧
    (quotNearest? Format.binary64 (.finite .positive 5 (-1074) (by decide))
      (.finite .positive 1 1 (by decide))).bind exact = some (2, -1074) := by
  rw [quotNearest?_eq_tn spec64, quotNearest?_eq_tn spec64]; decide +kernel

/-- `/Float` keeps only an exact quotient: `3 / 2` at binary32 is `1.5`, and `1 / 3`, which no datum
is, has no value. -/
example : (quot? Format.binary32 (.finite .positive 3 0 (by decide))
      (.finite .positive 1 1 (by decide))).bind exact = some (12582912, -23) ∧
    quot? Format.binary32 (.finite .positive 1 0 (by decide)) (.finite .positive 3 0 (by decide)) = none := by
  rw [quot?_eq_tn spec32, quot?_eq_tn spec32]; decide +kernel

/-! ## A decimal literal -/

/-- At binary32 a result of `ofDecimal?` at a nonzero decimal is a positive finite datum of the
format, and positive zero is not nearer `m·10^x` than it. -/
example {m : Nat} {x : Int} {u : UnpackedFloat} (hm : 0 < m) (h : ofDecimal? Format.binary32 b32' m x = some u) :
    ∃ m' q hm', u = .finite .positive m' q hm' ∧ Datum Format.binary32 u ∧
      tnGap (m * 10 ^ x.toNat * 2 ^ shift 24 8) (m' * 2 ^ (q + (shift 24 8 : Int)).toNat * 10 ^ (-x).toNat) ≤
        tnGap (m * 10 ^ x.toNat * 2 ^ shift 24 8) (0 * 10 ^ (-x).toNat) := by
  obtain ⟨m', q, hm', rfl, hd, hn⟩ := ofDecimal?_nearest spec32 hm h
  exact ⟨m', q, hm', rfl, hd, (hn (.zero .positive) 0 trivial rfl).1⟩

/-- `0.1` at binary32 is `13421773·2^(−27)` and at binary64 `7205759403792794·2^(−56)`. -/
example : (ofDecimal? Format.binary32 b32' 1 (-1)).bind exact = some (13421773, -27) ∧
    (ofDecimal? Format.binary64 b64' 1 (-1)).bind exact = some (7205759403792794, -56) := by
  decide +kernel
/-- `1e10` at binary32, `10^10 = 9765625·2^10`, is held exactly (an exact product, `x ≥ 0`). -/
example : (ofDecimal? Format.binary32 b32' 1 10).bind exact = some (9765625, 10) := by
  decide +kernel
/-- `16777217 = 2^24 + 1` is halfway between the binary32 data `2^24` and `2^24 + 2`, and
`9007199254740993 = 2^53 + 1` between the binary64 data `2^53` and `2^53 + 2`: `ofDecimal?` names no
datum at a tie (the text names none). -/
example : ofDecimal? Format.binary32 b32' 16777217 0 = none ∧
    ofDecimal? Format.binary64 b64' 9007199254740993 0 = none := by
  decide +kernel

/-! ## Square root -/

/-- At binary64 a result of `sqrt?` at a datum is a positive finite datum whose square is the
operand, and no other datum magnitude squares to it. -/
example {m : Nat} {q : Int} {hm : 0 < m} {u : UnpackedFloat}
    (hd : Datum Format.binary64 (.finite .positive m q hm))
    (h : sqrt? Format.binary64 (.finite .positive m q hm) = some u) :
    ∃ r q' hr, u = .finite .positive r q' hr ∧ Datum Format.binary64 u ∧
      r * 2 ^ (q' + (shift 53 11 : Int)).toNat * (r * 2 ^ (q' + (shift 53 11 : Int)).toNat) =
        m * 2 ^ (q + 2 * (shift 53 11 : Int)).toNat := by
  obtain ⟨r, q', hr, rfl, hd', -, hsq, -⟩ := sqrt?_nearest spec64 hd h
  exact ⟨r, q', hr, rfl, hd', hsq⟩

/-- The root of `2^(−148)`, the binary32 datum `2^(−74)`, and of `9·2^(−1074)` at binary64,
`3·2^(−537)`; the root of 2 is no datum, and `sqrt?` names none. -/
example : (sqrt? Format.binary32 (.finite .positive 1 (-148) (by decide))).bind exact = some (8388608, -97) ∧
    (sqrt? Format.binary64 (.finite .positive 9 (-1074) (by decide))).bind exact =
      some (6755399441055744, -588) ∧
    sqrt? Format.binary64 (.finite .positive 1 1 (by decide)) = none := by
  decide +kernel

end KCore.FloatRoundRestTest
