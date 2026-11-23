/-
  KCore. At a format with `p ≥ 2` and `e ≥ 2` the rounding `held?` searches with (`nearest?`,
  FloatDomain.lean: `normalize` kept where the result is a nonzero datum) is the rounding of
  FloatThin.lean (`tnNearest?`, over `tnRound`), which FloatThinRound.lean proves to be the rounding
  to the nearest datum, a tie to the even significand. From the two definitions alone:

  - `fnr_round`: `round s sg m q` for `m > 0` in closed form. With `t` the exponent the format gives
    the last digit of `m·2^q` (`targetExponent`), the significand is the integer `n` nearest
    `m·2^q / 2^t`, a tie to the even one (`fnr_shr`: the round bit and the sticky bit of a right
    shift by `k` say how `m mod 2^k` compares with `2^k / 2`); the result is a zero at `n = 0`,
    `2^(p−1)` at `t + 1` at `n = 2^p`, and `n` at `t` otherwise.
  - `fnr_tnRound`: `tnRound` at `|a|·2^q` computes the same `t` (`fnr_tnLog`) and the same `n`.
  - `nearest?_eq_tn`: so `nearest? s a q = tnNearest? p e a q` at every `a` and `q`. The one place
    the two could part is `tnRound`'s test that its result is a datum of the format; under the
    guard both write (at most the largest finite datum) it holds wherever `n ≠ 0`
    (`tnNearest?_isSome`), and at `n = 0` both give none.
  - `nearest?_nearest`: a result of `nearest?` is a finite datum of the format `s` (`Datum`), no
    datum of the format is nearer, and at a tie its significand is even (`tnRound_nearest`).
  - `held?_eq_tn`: `held?` is `tnHeld?`.

  `quotNearest?` rounds by `UnpackedFloat.div`, not by `nearest?`; nothing here is about it.
-/
import KcoreSpec.FloatThinRound
import KcoreSpec.FloatUnpack
set_option autoImplicit false
namespace KCore.KFloat
open Float.Model Float.Model.UnpackedFloat

/-! ## A right shift and its two residual bits -/

theorem fnr_shr_succ (em : ExtendedMantissa) (k : Nat) :
    em >>> (k + 1) = (em >>> k).shiftRightOne := rfl

/-- `⟨m, false, false⟩` shifted right by `k`: the mantissa is `m / 2^k`, the round bit says that the
dropped part `m mod 2^k` is at least half of `2^k`, the sticky bit that it is neither 0 nor that
half. -/
theorem fnr_shr (m k : Nat) : ExtendedMantissa.mk m false false >>> k =
    ExtendedMantissa.mk (m / 2 ^ k) (decide (2 ^ k ≤ 2 * (m % 2 ^ k)))
      (decide (m % 2 ^ k ≠ 0 ∧ 2 * (m % 2 ^ k) ≠ 2 ^ k)) := by
  induction k with
  | zero =>
    have : ExtendedMantissa.mk m false false >>> (0 : Nat) = ⟨m, false, false⟩ := rfl
    rw [this]; simp [Nat.mod_one]
  | succ k ih =>
    rw [fnr_shr_succ, ih]
    have hr := Nat.mod_lt m (Nat.two_pow_pos k)
    have hb := Nat.mod_lt (m / 2 ^ k) (show 0 < 2 by decide)
    have hs := Nat.mod_pow_succ (x := m) (b := 2) (k := k)
    have hd : m / 2 ^ k / 2 = m / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [ExtendedMantissa.shiftRightOne, hd, hs]
    simp only [hP]
    generalize m / 2 ^ k % 2 = b at *
    generalize m % 2 ^ k = r at *
    generalize 2 ^ k = P at *
    have hb' : b = 0 ∨ b = 1 := by omega
    clear hd hs hP ih
    congr 1
    · rcases hb' with rfl | rfl
      · exact (decide_eq_false (by omega)).symm
      · exact (decide_eq_true (by omega)).symm
    · rw [← Bool.decide_or]
      rcases hb' with rfl | rfl <;> exact decide_eq_decide.2 (by omega)

theorem fnr_shr_mantissa (m k : Nat) : (ExtendedMantissa.mk m false false >>> k).mantissa = m / 2 ^ k := by
  rw [fnr_shr]

/-- The mantissa of an exact `m` shifted right by `k` and rounded by its residual bits is the
integer nearest `m / 2^k`, a tie to the even one. -/
theorem fnr_rounded (m k : Nat) :
    tnNearInt true m (2 ^ k) = some ((⟨m, false, false⟩ : ExtendedMantissa) >>> k).roundedMantissa := by
  rw [fnr_shr]
  have hr := Nat.mod_lt m (Nat.two_pow_pos k)
  unfold tnNearInt ExtendedMantissa.roundedMantissa
  generalize m % 2 ^ k = r at *
  generalize m / 2 ^ k = t
  generalize 2 ^ k = P at *
  by_cases h1 : 2 * r < P
  · simp only [h1, ↓reduceIte]; rw [decide_eq_false (by omega : ¬ P ≤ 2 * r)]
    by_cases h0 : r = 0
    · rw [decide_eq_false (by omega : ¬ (r ≠ 0 ∧ 2 * r ≠ P))]; rfl
    · rw [decide_eq_true (by omega : (r ≠ 0 ∧ 2 * r ≠ P))]; rfl
  · simp only [h1, ↓reduceIte]; rw [decide_eq_true (by omega : P ≤ 2 * r)]
    by_cases h2 : P < 2 * r
    · simp only [h2, ↓reduceIte]; rw [decide_eq_true (by omega : (r ≠ 0 ∧ 2 * r ≠ P))]; rfl
    · simp only [h2, ↓reduceIte]; rw [decide_eq_false (by omega : ¬ (r ≠ 0 ∧ 2 * r ≠ P))]
      simp only [ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
      congr 1
      split <;> omega

theorem fnr_log2_mul_pow {m : Nat} (hm : 0 < m) (k : Nat) : (m * 2 ^ k).log2 = m.log2 + k := by
  have h1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hm)
  have h2 := Nat.lt_log2_self (n := m)
  rw [Nat.log2_eq_iff (Nat.pos_iff_ne_zero.1 (Nat.mul_pos hm (Nat.two_pow_pos k)))]
  constructor
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1
  · rw [show m.log2 + k + 1 = m.log2 + 1 + k by omega, Nat.pow_add]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).2 h2

/-! ## `round` in closed form -/

/-- A zero where the significand is 0, the finite datum otherwise. -/
def fnrOut (sg : Sign) (m : Nat) (q : Int) : UnpackedFloat :=
  if h : m = 0 then .zero sg else .finite sg m q (Nat.pos_of_ne_zero h)

/-- `roundWithAccuracy` at an exact mantissa: the first shift to the exponent of the last digit, the
rounded mantissa `n`, and the second shift for an `n` of one digit too many. -/
theorem fnr_rwa (s : Format) (sg : Sign) (m : Nat) (e : Int) :
    roundWithAccuracy s sg m e .exact =
      let j := (s.targetExponent (totalExponent m e) - e).toNat
      let n := (ExtendedMantissa.mk m false false >>> j).roundedMantissa
      let j2 := (s.targetExponent (totalExponent n (e + (j : Int))) - (e + (j : Int))).toNat
      fnrOut sg (n / 2 ^ j2) (e + (j : Int) + (j2 : Int)) := by
  unfold roundWithAccuracy shiftToTargetExponent shiftToExponent fnrOut
  simp only [ExtendedMantissa.ofMantissaAndAccuracy, fnr_shr_mantissa]

/-- `round s sg m q` for `m > 0`, with `t` the exponent the format gives the value's last digit:
the significand is the integer `n` nearest `m·2^q / 2^t`, a tie to the even one; the result is a
zero where `n = 0`, `2^(p−1)` at `t + 1` where `n = 2^p`, and `n` at `t` otherwise. -/
theorem fnr_round (s : Format) (sg : Sign) {m : Nat} (q : Int) (hm : 0 < m) :
    ∃ n, tnNearInt true (m * 2 ^ (q - s.targetExponent (totalExponent m q)).toNat)
        (2 ^ (s.targetExponent (totalExponent m q) - q).toNat) = some n ∧
      round s sg m q =
        if n = 2 ^ s.mantissaBits then fnrOut sg (2 ^ (s.mantissaBits - 1)) (s.targetExponent (totalExponent m q) + 1)
        else fnrOut sg n (s.targetExponent (totalExponent m q)) := by
  have hmin : s.minExponent ≤ s.targetExponent (totalExponent m q) := Int.le_max_right ..
  have hT : ∀ x, s.targetExponent x = max (x - s.mantissaBits) s.minExponent := fun _ => rfl
  have hp1 : 1 ≤ s.mantissaBits := by rw [fu_mantissaBits]; omega
  generalize ht : s.targetExponent (totalExponent m q) = t at *
  unfold round decreaseExponent
  simp only [ht]
  rw [fnr_rwa]
  have hm1 : m <<< (q - t).toNat = m * 2 ^ (q - t).toNat := Nat.shiftLeft_eq ..
  have ht1 : s.targetExponent (totalExponent (m <<< (q - t).toNat) (q - ((q - t).toNat : Int))) = t := by
    have : totalExponent (m <<< (q - t).toNat) (q - ((q - t).toNat : Int)) = totalExponent m q := by
      unfold totalExponent
      rw [hm1, fnr_log2_mul_pow hm]; omega
    rw [this, ht]
  simp only [ht1]
  have hj : (t - (q - ((q - t).toNat : Int))).toNat = (t - q).toNat := by omega
  have he1 : q - ((q - t).toNat : Int) + ((t - q).toNat : Int) = t := by omega
  rw [hj, he1, hm1]
  have hn := fnr_rounded (m * 2 ^ (q - t).toNat) (t - q).toNat
  generalize (ExtendedMantissa.mk (m * 2 ^ (q - t).toNat) false false >>> (t - q).toNat).roundedMantissa = n at *
  refine ⟨n, hn, ?_⟩
  -- `n ≤ 2^p`: the value is below `2^p` units of its last digit
  have hnp : n ≤ 2 ^ s.mantissaBits := by
    obtain ⟨s1, -, -⟩ := tnNearInt_spec (Nat.two_pow_pos _) hn
    have h2 := Nat.lt_log2_self (n := m)
    have hlt : m * 2 ^ (q - t).toNat < 2 ^ s.mantissaBits * 2 ^ (t - q).toNat := by
      have ht' : (m.log2 : Int) + 1 + q - s.mantissaBits ≤ t := by
        rw [← ht, hT]; exact Int.le_max_left ..
      calc m * 2 ^ (q - t).toNat < 2 ^ (m.log2 + 1) * 2 ^ (q - t).toNat :=
            (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 h2
        _ = 2 ^ (m.log2 + 1 + (q - t).toNat) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (s.mantissaBits + (t - q).toNat) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = _ := Nat.pow_add 2 _ _
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_ge
    intro hge
    have := Nat.mul_le_mul_right (2 ^ (t - q).toNat) hge
    rw [Nat.succ_mul] at this
    have hpos := Nat.two_pow_pos (t - q).toNat
    generalize 2 ^ s.mantissaBits * 2 ^ (t - q).toNat = X at *
    generalize n * 2 ^ (t - q).toNat = Y at *
    generalize 2 ^ (t - q).toNat = J at *
    omega
  by_cases hc : n = 2 ^ s.mantissaBits
  · have hte : totalExponent n t = (s.mantissaBits : Int) + 1 + t := by
      unfold totalExponent; rw [hc, Nat.log2_two_pow]
    have hsh : (s.targetExponent (totalExponent n t) - t).toNat = 1 := by rw [hte, hT]; omega
    rw [hsh, hc, Nat.pow_one]
    simp only [↓reduceIte]
    have : 2 ^ s.mantissaBits / 2 = 2 ^ (s.mantissaBits - 1) := by
      rw [tn_pow_pred hp1]; omega
    rw [this]; rfl
  · have hlog : n.log2 + 1 ≤ s.mantissaBits := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, Nat.log2_zero]; omega
      · have := (Nat.log2_lt (Nat.pos_iff_ne_zero.1 h0) (k := s.mantissaBits)).2 (by omega)
        omega
    have hsh : (s.targetExponent (totalExponent n t) - t).toNat = 0 := by
      rw [hT]; unfold totalExponent; omega
    rw [hsh, Nat.pow_zero, Nat.div_one]
    simp only [hc, ↓reduceIte, Int.natCast_zero, Int.add_zero]

/-! ## The two formats -/

/-- The format `s` of `spec? p e` in the terms of `shift`: `p` significand digits, the smallest
exponent `1 − shift`, the largest exponent field `2^e − 2` twice the bias. -/
theorem fnr_format {p e : Nat} {s : Format} (hs : spec? p e = some s) :
    2 ≤ p ∧ 2 ≤ e ∧ s.mantissaBitsWithoutImplicit = p - 1 ∧ s.mantissaBits = p ∧
      shift p e = s.exponentBias + (p - 1) ∧ 2 ^ e - 2 = 2 * s.exponentBias ∧
      s.minExponent = 1 - (shift p e : Int) := by
  unfold spec? at hs
  split at hs
  · rename_i h
    cases hs
    have hmin := fu_minExponent ⟨p - 1, by omega, e, h.2⟩
    have hb := fu_two_pow_exponentBits ⟨p - 1, by omega, e, h.2⟩
    have hsh : shift p e = Format.exponentBias ⟨p - 1, by omega, e, h.2⟩ + (p - 1) := rfl
    dsimp only at hmin hb ⊢
    refine ⟨h.1, h.2, rfl, by rw [fu_mantissaBits]; dsimp only; omega, hsh, by omega, by omega⟩
  · cases hs

/-- `tnLog` at `m·2^q`: the position of the leading digit of `m`, moved by `q`. -/
theorem fnr_tnLog {m : Nat} (hm : 0 < m) (q : Int) :
    tnLog (m * 2 ^ q.toNat) (2 ^ (-q).toNat) = (m.log2 : Int) + q := by
  have h1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hm)
  unfold tnLog
  dsimp only
  rw [fnr_log2_mul_pow hm, Nat.log2_two_pow]
  have hk : ((m.log2 + q.toNat : Nat) : Int) - ((-q).toNat : Nat) = (m.log2 : Int) + q := by omega
  rw [hk]
  have hc : 2 ^ (-q).toNat * 2 ^ ((m.log2 : Int) + q).toNat ≤
      m * 2 ^ q.toNat * 2 ^ (-((m.log2 : Int) + q)).toNat := by
    calc 2 ^ (-q).toNat * 2 ^ ((m.log2 : Int) + q).toNat
        = 2 ^ ((-q).toNat + ((m.log2 : Int) + q).toNat) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (m.log2 + (q.toNat + (-((m.log2 : Int) + q)).toNat)) := by congr 1; omega
      _ = 2 ^ m.log2 * 2 ^ (q.toNat + (-((m.log2 : Int) + q)).toNat) := Nat.pow_add 2 _ _
      _ ≤ m * 2 ^ (q.toNat + (-((m.log2 : Int) + q)).toNat) := Nat.mul_le_mul_right _ h1
      _ = _ := by rw [Nat.pow_add, Nat.mul_assoc]
  simp only [hc, ↓reduceIte]

/-- `tnRound` at `m·2^q` for `p ≥ 2`, with `t` the exponent of the last digit: its significand is
the integer nearest `m·2^q / 2^t`, written as in `fnr_round`. -/
theorem fnr_tnRound {p e : Nat} (sg : Sign) {m : Nat} (q : Int) (hp : 2 ≤ p) (hm : 0 < m) {t : Int}
    (ht : t = max ((m.log2 : Int) + 1 + q - p) (1 - (shift p e : Int))) :
    tnRound p e sg (m * 2 ^ q.toNat) (2 ^ (-q).toNat) =
      (tnNearInt true (m * 2 ^ (q - t).toNat) (2 ^ (t - q).toNat)).bind fun n =>
        if n = 2 ^ p then tnMk? p e sg (2 ^ (p - 1)) (t + 1) else tnMk? p e sg n t := by
  unfold tnRound
  dsimp only
  rw [fnr_tnLog hm]
  have hq : max ((m.log2 : Int) + q - ((p - 1 : Nat) : Int)) (1 - (shift p e : Int)) = t := by omega
  rw [hq, decide_eq_true hp]
  have hA : m * 2 ^ q.toNat * 2 ^ (-t).toNat =
      m * 2 ^ (q - t).toNat * 2 ^ (q.toNat + (-t).toNat - (q - t).toNat) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  have hB : 2 ^ (-q).toNat * 2 ^ t.toNat =
      2 ^ (t - q).toNat * 2 ^ (q.toNat + (-t).toNat - (q - t).toNat) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hA, hB, tnNearInt_scale _ _ _ (Nat.two_pow_pos _)]

/-- `normalize` at a nonzero `a` rounds `|a|` with the sign of `a`. -/
theorem fnr_normalize (s : Format) {a : Int} (q : Int) (z : Sign) (ha : a ≠ 0) :
    normalize s a q z = round s (tnSign a) a.natAbs q := by
  unfold normalize tnSign
  rcases Int.lt_trichotomy a 0 with h | h | h
  · rw [Int.compare_eq_lt.2 h]
    simp only [h, ↓reduceIte]
    rw [show (-a).toNat = a.natAbs by omega]
  · exact absurd h ha
  · rw [Int.compare_eq_gt.2 h]
    simp only [show ¬ a < 0 by omega, ↓reduceIte]
    rw [show a.toNat = a.natAbs by omega]

/-- `nearest?`'s match keeps `fnrOut` where its significand is not 0. -/
theorem fnr_keep (sg : Sign) (m : Nat) (q : Int) :
    (match fnrOut sg m q with
      | .finite sg' m' e' h' => some (UnpackedFloat.finite sg' m' e' h')
      | _ => none) = if h : 0 < m then some (.finite sg m q h) else none := by
  unfold fnrOut
  by_cases h : m = 0
  · subst h; rfl
  · simp only [h, ↓reduceDIte, Nat.pos_of_ne_zero h]

/-- A datum of the format in the thin model's form is a datum of the format `s`. -/
theorem fnr_datum_iff {p e : Nat} {s : Format} (hs : spec? p e = some s) (u : UnpackedFloat) :
    tnIsDatum p e u = true ↔ Datum s u := by
  obtain ⟨hp, he, hw, hpb, hsh, hE, -⟩ := fnr_format hs
  cases u with
  | finite sg m q hm =>
    simp only [tnIsDatum, Datum, Bool.or_eq_true, decide_eq_true_eq, hw, hpb]
    omega
  | _ => simp [tnIsDatum, Datum]


/-- The largest finite value of `s` is the largest finite datum of `(p, e)`. -/
theorem fnr_max {p e : Nat} {s : Format} (hs : spec? p e = some s) :
    ∃ M Q, exact (maxValue s) = some (M, Q) ∧ (tnMax? p e).bind exact = some (M, Q) := by
  obtain ⟨hp, he, hw, hpb, hsh, hE, -⟩ := fnr_format hs
  obtain ⟨h0, hm⟩ := tnMax?_normal (show 1 ≤ p by omega) he
  refine ⟨_, _, exact_maxValue s, ?_⟩
  rw [hm, hpb, hw]
  simp only [Option.bind_some, exact, Sign.apply, Option.some.injEq, Prod.mk.injEq, true_and]
  omega

/-- Where `m·2^q` is a datum of the format, `nearest?`'s match gives what `tnMk?` gives. -/
theorem fnr_mk {p e : Nat} {sg : Sign} {m : Nat} {q : Int} (h : (tnMk? p e sg m q).isSome = true) :
    (match fnrOut sg m q with
      | .finite sg' m' e' h' => some (UnpackedFloat.finite sg' m' e' h')
      | _ => none) = tnMk? p e sg m q := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨hm, rfl, -⟩ := tnMk?_eq_some hu
  rw [fnr_keep, hu]
  simp only [hm, ↓reduceDIte]

/-! ## The two roundings are one -/

/-- **At a format with `p ≥ 2` and `e ≥ 2`, `nearest?` is `tnNearest?`**: the two roundings give the
same datum, or both none, at every `a·2^q`. -/
theorem nearest?_eq_tn {p e : Nat} {s : Format} (hs : spec? p e = some s) (a q : Int) :
    nearest? s a q = tnNearest? p e a q := by
  obtain ⟨hp, he, hw, hpb, hsh, hE, hmin⟩ := fnr_format hs
  obtain ⟨M, Q, hMQ, hMQ'⟩ := fnr_max hs
  by_cases hg : a ≠ 0 ∧ cmpScaled a.natAbs q M Q ≠ .gt
  case neg =>
    unfold nearest? tnNearest?
    rw [hMQ, hMQ']
    simp only [hg, ↓reduceIte]
  obtain ⟨ha, hle⟩ := hg
  have hm : 0 < a.natAbs := Int.natAbs_pos.2 ha
  have hT : s.targetExponent (totalExponent a.natAbs q) =
      max ((a.natAbs.log2 : Int) + 1 + q - p) (1 - (shift p e : Int)) := by
    unfold Format.targetExponent totalExponent; rw [hpb, hmin]
  obtain ⟨n, hn, hr⟩ := fnr_round s (tnSign a) q hm
  have hR := fnr_tnRound (e := e) (tnSign a) q hp hm hT
  rw [hn, Option.bind_some] at hR
  have hL : nearest? s a q =
      (match round s (tnSign a) a.natAbs q with
        | .finite sg' m' e' h' => some (UnpackedFloat.finite sg' m' e' h')
        | _ => none) := by
    unfold nearest?
    rw [hMQ]
    simp only [ne_eq, ha, not_false_eq_true, hle, and_self, ↓reduceIte]
    rw [fnr_normalize s q _ ha]
    generalize round s (tnSign a) a.natAbs q = r
    cases r <;> rfl
  have hRt : tnNearest? p e a q =
      tnRound p e (tnSign a) (a.natAbs * 2 ^ q.toNat) (2 ^ (-q).toNat) := by
    unfold tnNearest?
    rw [hMQ']
    simp only [ne_eq, ha, not_false_eq_true, hle, and_self, ↓reduceIte]
  by_cases hlo : 2 ^ (-q).toNat < a.natAbs * 2 ^ q.toNat * 2 ^ shift p e
  · -- above half the smallest positive datum: the thin rounding has a value, the same datum
    have hsome := tnNearest?_isSome (by omega) (by omega) hMQ' hle hlo (fun h1 => by omega)
    rw [hRt, hR] at hsome
    rw [hL, hRt, hR, hr, hpb]
    by_cases hc : n = 2 ^ p
    · simp only [hc, ↓reduceIte] at hsome ⊢
      exact fnr_mk hsome
    · simp only [hc, ↓reduceIte] at hsome ⊢
      exact fnr_mk hsome
  · -- at half the smallest positive datum or below: the nearest integer is 0, and both are none
    have hn0 : n = 0 := by
      obtain ⟨s1, -, s3⟩ := tnNearInt_spec (Nat.two_pow_pos _) hn
      generalize s.targetExponent (totalExponent a.natAbs q) = t at *
      have h2A : a.natAbs * 2 ^ ((q - t).toNat + 1) ≤ 1 * 2 ^ (t - q).toNat :=
        tn_scale_le (D := a.natAbs) (y := q.toNat + shift p e) (N := 1) (x := (-q).toNat)
          (by rw [Nat.pow_add, ← Nat.mul_assoc, Nat.one_mul]; omega) (by omega)
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.one_mul] at h2A
      have hJ := Nat.two_pow_pos (t - q).toNat
      generalize a.natAbs * 2 ^ (q - t).toNat = A at *
      generalize 2 ^ (t - q).toNat = J at *
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact h0
      · exfalso
        have h1 : J ≤ n * J := Nat.le_mul_of_pos_left J h0
        have h2 : 2 ≤ n := by
          have := (s3 (Or.inl (by omega))).2
          omega
        have h3 := Nat.mul_le_mul_right J h2
        omega
    have hp2 := tn_two_le_pow (show 1 ≤ p by omega)
    rw [hL, hRt, hR, hr, hpb, hn0]
    simp only [show ¬ (0 = 2 ^ p) by omega, ↓reduceIte]
    rw [fnr_keep]
    rfl

/-- `held?` at a format with `p ≥ 2` and `e ≥ 2` is `tnHeld?`. -/
theorem held?_eq_tn {p e : Nat} {s : Format} (hs : spec? p e = some s) : held? s = tnHeld? p e := by
  have : nearest? s = tnNearest? p e := funext fun a => funext fun q => nearest?_eq_tn hs a q
  rw [held?_eq_heldBy, this]; rfl

/-- **`nearest?` rounds to the nearest datum of the format, a tie to the even significand**
(`p ≥ 2`, `e ≥ 2`). A result of `nearest? s a q` is a finite datum `m·2^q'` of the format `s` with
the sign of `a`; no zero or finite datum `d` of the format is nearer `a·2^q`; and where a datum of
another value is as near, `m` is even. Magnitudes are counted in units of `2^(−shift)` (`tnMag`):
`|a·2^q|` is `N / D` for `N = |a|·2^q⁺` and `D = 2^((−q)⁺)`, and the distance of `N / D` from a
magnitude of `w` units is `tnGap (N·2^shift) (w·D)`, in units of `2^(−shift) / D`. -/
theorem nearest?_nearest {p e : Nat} {s : Format} (hs : spec? p e = some s) {a q : Int}
    {u : UnpackedFloat} (h : nearest? s a q = some u) :
    ∃ m q' hm, u = .finite (tnSign a) m q' hm ∧ Datum s u ∧
      ∀ d w, Datum s d → tnMag p e d = some w →
        tnGap (a.natAbs * 2 ^ q.toNat * 2 ^ shift p e)
            (m * 2 ^ (q' + (shift p e : Int)).toNat * 2 ^ (-q).toNat) ≤
          tnGap (a.natAbs * 2 ^ q.toNat * 2 ^ shift p e) (w * 2 ^ (-q).toNat) ∧
        (tnGap (a.natAbs * 2 ^ q.toNat * 2 ^ shift p e)
            (m * 2 ^ (q' + (shift p e : Int)).toNat * 2 ^ (-q).toNat) =
            tnGap (a.natAbs * 2 ^ q.toNat * 2 ^ shift p e) (w * 2 ^ (-q).toNat) →
          w ≠ m * 2 ^ (q' + (shift p e : Int)).toNat → m % 2 = 0) := by
  obtain ⟨hp, -⟩ := fnr_format hs
  rw [nearest?_eq_tn hs] at h
  have hd := (fnr_datum_iff hs u).1 (tnNearest?_datum h)
  unfold tnNearest? at h
  split at h
  · split at h
    · rename_i hg
      have hN : 0 < a.natAbs * 2 ^ q.toNat :=
        Nat.mul_pos (Int.natAbs_pos.2 hg.1) (Nat.two_pow_pos _)
      obtain ⟨m, q', hm, rfl, hnear⟩ := tnRound_nearest (by omega) hN (Nat.two_pow_pos _) h
      exact ⟨m, q', hm, rfl, hd, fun d w hdd hw => hnear d w ((fnr_datum_iff hs d).2 hdd) hw⟩
    · cases h
  · cases h

end KCore.KFloat
