/-
  KCore. At a format with `p ≥ 2` and `e ≥ 2`, the three operations whose rounding FloatNearest.lean
  leaves aside: `quot?` (`/Float`, over `UnpackedFloat.div`, `quotNearest?`), `ofDecimal?` (a decimal literal's
  datum, over `ofScientific`) and `sqrt?` (`sqrtFloat`, over `UnpackedFloat.sqrt`).

  - `frr_rwa_tn`: `roundWithAccuracy` at the integer part `A / B` with the accuracy of the dropped
    fraction (`accuracyOfFraction (A % B) B`) and an exponent `τ` at most the last digit's, `t`,
    computes the rounding of the rational `A·2^τ / B` in closed form: the significand is the integer
    nearest `A·2^τ / (B·2^t)`, a tie to the even one; `2^(p−1)` at `t + 1` where that is `2^p`.
    The round and sticky bits of the shifts are those of the rational (`frrEm`, `frr_shr`).
  - `frr_div`: `div` at two finite data is that rounding of the exact quotient, `divCore` giving an
    exponent at most the quotient's last digit.
  - `quotNearest?_eq_tn`: so `quotNearest? s = tnQuotNearest? p e`, and `quotNearest?_nearest`: a
    result of `quotNearest?` is a finite datum of the format, none nearer the quotient, of even
    significand at a tie (`tnRound_nearest`); `quot?_eq_tn` and `quot?_nearest`: the same of `quot?`
    and `tnQuot?`, which keep that result where it is the quotient itself.
  - `ofDecimal?_nearest`: a result of `ofDecimal?` at a nonzero `m·10^x` is the rounding of that
    rational, so the same holds of it: `ofScientific` rounds an exact product (`x ≥ 0`) or divides
    (`x < 0`, `frr_div`).
  - `sqrt?_nearest`: `sqrt?` keeps only a result whose square is the operand, so a result is the
    exact root; it is also a datum of the format (it is `nearest?` at the root, the root's exponent
    being at most its last digit's and the root at most the largest finite datum), so no datum is
    nearer the root and no other datum is as near.
-/
import KcoreSpec.FloatNearest
set_option autoImplicit false
namespace KCore.KFloat
open Float.Model Float.Model.UnpackedFloat

/-! ## The residual bits of a rational -/

/-- The extended mantissa of the rational `A / B`: its integer part, the round bit (the fraction is
at least a half) and the sticky bit (the fraction is neither 0 nor a half). -/
def frrEm (A B : Nat) : ExtendedMantissa :=
  ⟨A / B, decide (B ≤ 2 * (A % B)), decide (A % B ≠ 0 ∧ 2 * (A % B) ≠ B)⟩

theorem frr_shr1 (A C : Nat) (hC : 0 < C) : (frrEm A C).shiftRightOne = frrEm A (C * 2) := by
  have hm : A % (C * 2) = A % C + C * (A / C % 2) := Nat.mod_mul
  have hd : A / C / 2 = A / (C * 2) := Nat.div_div_eq_div_mul ..
  have hr := Nat.mod_lt A hC
  have hb := Nat.mod_lt (A / C) (show 0 < 2 by decide)
  simp only [frrEm, ExtendedMantissa.shiftRightOne, hd, hm]
  generalize A / C % 2 = b at *
  generalize A % C = r at *
  have hb' : b = 0 ∨ b = 1 := by omega
  congr 1
  · rcases hb' with rfl | rfl
    · exact (decide_eq_false (by omega)).symm
    · exact (decide_eq_true (by omega)).symm
  · rw [← Bool.decide_or]
    rcases hb' with rfl | rfl <;> exact decide_eq_decide.2 (by omega)

/-- Shifting the extended mantissa of `A / B` right by `k` gives that of `A / (B·2^k)`. -/
theorem frr_shr (A B k : Nat) (hB : 0 < B) : frrEm A B >>> k = frrEm A (B * 2 ^ k) := by
  induction k with
  | zero =>
    have : frrEm A B >>> (0 : Nat) = frrEm A B := rfl
    rw [this, Nat.pow_zero, Nat.mul_one]
  | succ k ih =>
    rw [fnr_shr_succ, ih, frr_shr1 _ _ (Nat.mul_pos hB (Nat.two_pow_pos k)), Nat.pow_succ,
      Nat.mul_assoc]

/-- The integer part of `A / B` with the accuracy of its fraction is the extended mantissa of
`A / B`. -/
theorem frr_ofAcc (A B : Nat) (hB : 0 < B) :
    ExtendedMantissa.ofMantissaAndAccuracy (A / B) (accuracyOfFraction (A % B) B) = frrEm A B := by
  unfold accuracyOfFraction frrEm
  by_cases h0 : A % B = 0
  · simp only [h0, ↓reduceIte, ExtendedMantissa.ofMantissaAndAccuracy]
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  · simp only [h0, ↓reduceIte]
    rcases Nat.lt_trichotomy (2 * (A % B)) B with h | h | h
    · rw [Nat.compare_eq_lt.2 h]
      simp only [ExtendedMantissa.ofMantissaAndAccuracy]
      rw [decide_eq_false (by omega), decide_eq_true (by omega)]
    · rw [Nat.compare_eq_eq.2 h]
      simp only [ExtendedMantissa.ofMantissaAndAccuracy]
      rw [decide_eq_true (by omega), decide_eq_false (by omega)]
    · rw [Nat.compare_eq_gt.2 h]
      simp only [ExtendedMantissa.ofMantissaAndAccuracy]
      rw [decide_eq_true (by omega), decide_eq_true (by omega)]

/-- The rounded mantissa of `A / B` is the integer nearest `A / B`, a tie to the even one. -/
theorem frr_rounded (A B : Nat) (hB : 0 < B) :
    tnNearInt true A B = some (frrEm A B).roundedMantissa := by
  have hr := Nat.mod_lt A hB
  unfold tnNearInt frrEm ExtendedMantissa.roundedMantissa
  generalize A % B = r at *
  generalize A / B = t
  by_cases h1 : 2 * r < B
  · simp only [h1, ↓reduceIte]; rw [decide_eq_false (by omega : ¬ B ≤ 2 * r)]
    by_cases h0 : r = 0
    · rw [decide_eq_false (by omega : ¬ (r ≠ 0 ∧ 2 * r ≠ B))]; rfl
    · rw [decide_eq_true (by omega : (r ≠ 0 ∧ 2 * r ≠ B))]; rfl
  · simp only [h1, ↓reduceIte]; rw [decide_eq_true (by omega : B ≤ 2 * r)]
    by_cases h2 : B < 2 * r
    · simp only [h2, ↓reduceIte]; rw [decide_eq_true (by omega : (r ≠ 0 ∧ 2 * r ≠ B))]; rfl
    · simp only [h2, ↓reduceIte]; rw [decide_eq_false (by omega : ¬ (r ≠ 0 ∧ 2 * r ≠ B))]
      simp only [ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
      congr 1
      split <;> omega

/-! ## `roundWithAccuracy` at a rational -/

/-- `roundWithAccuracy` at the integer part of `A / B`, the accuracy of its fraction and the
exponent `τ`: the first shift to the last digit's exponent, the rounded mantissa `n`, the second
shift for an `n` of one digit too many. -/
theorem frr_rwa (s : Format) (sg : Sign) (A B : Nat) (τ : Int) (hB : 0 < B) :
    roundWithAccuracy s sg (A / B) τ (accuracyOfFraction (A % B) B) =
      let j := (s.targetExponent (totalExponent (A / B) τ) - τ).toNat
      let n := (frrEm A (B * 2 ^ j)).roundedMantissa
      let j2 := (s.targetExponent (totalExponent n (τ + (j : Int))) - (τ + (j : Int))).toNat
      fnrOut sg (n / 2 ^ j2) (τ + (j : Int) + (j2 : Int)) := by
  unfold roundWithAccuracy shiftToTargetExponent shiftToExponent fnrOut
  simp only [frr_ofAcc A B hB, frr_shr A B _ hB]
  simp only [ExtendedMantissa.ofMantissaAndAccuracy, fnr_shr_mantissa]

/-- The second shift: an `n ≤ 2^p` at the exponent `t ≥ emin` stays where `n < 2^p`, and `2^p` is
`2^(p−1)` at `t + 1`. -/
theorem frr_tail (s : Format) (sg : Sign) {n : Nat} {t : Int} (hmin : s.minExponent ≤ t)
    (hnp : n ≤ 2 ^ s.mantissaBits) :
    fnrOut sg (n / 2 ^ (s.targetExponent (totalExponent n t) - t).toNat)
        (t + ((s.targetExponent (totalExponent n t) - t).toNat : Int)) =
      if n = 2 ^ s.mantissaBits then fnrOut sg (2 ^ (s.mantissaBits - 1)) (t + 1)
      else fnrOut sg n t := by
  have hT : ∀ x, s.targetExponent x = max (x - s.mantissaBits) s.minExponent := fun _ => rfl
  have hp1 : 1 ≤ s.mantissaBits := by rw [fu_mantissaBits]; omega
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

/-! ## The exponent of the last digit of a rational -/

/-- `tnLog N D` is the only `k` with `2^k ≤ N / D < 2^(k+1)`. -/
theorem frr_tnLog_eq {N D : Nat} (hN : 0 < N) (hD : 0 < D) (k : Int)
    (h1 : D * 2 ^ k.toNat ≤ N * 2 ^ (-k).toNat)
    (h2 : N * 2 ^ (-(k + 1)).toNat < D * 2 ^ (k + 1).toNat) : tnLog N D = k := by
  obtain ⟨s1, s2⟩ := tnLog_spec hN hD
  generalize tnLog N D = k' at s1 s2
  rcases Int.lt_trichotomy k' k with h | h | h
  · exfalso
    have := tn_scale_lt (t := (-k).toNat) (z := k.toNat) s2 (by omega)
    exact absurd h1 (Nat.not_le.2 this)
  · exact h
  · exfalso
    have := tn_scale_lt (t := (-k').toNat) (z := k'.toNat) h2 (by omega)
    exact absurd s1 (Nat.not_le.2 this)

/-- `A·2^τ / B` with `B ≤ A` has its leading digit at the leading digit of `A / B`, moved by `τ`. -/
theorem frr_tnLog_div {A B : Nat} (hB : 0 < B) (hAB : B ≤ A) (τ : Int) :
    tnLog (A * 2 ^ τ.toNat) (B * 2 ^ (-τ).toNat) = ((A / B).log2 : Int) + τ := by
  have hq : 0 < A / B := Nat.div_pos hAB hB
  have l1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hq)
  have l2 := Nat.lt_log2_self (n := A / B)
  generalize (A / B).log2 = l at l1 l2
  have b1 : B * 2 ^ l ≤ A :=
    Nat.le_trans (Nat.mul_le_mul_left _ l1) (Nat.mul_div_le A B)
  have b2 : A < B * 2 ^ (l + 1) := by
    have := (Nat.div_lt_iff_lt_mul hB).1 l2; rwa [Nat.mul_comm] at this
  apply frr_tnLog_eq (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.mul_pos hB (Nat.two_pow_pos _))
  · have := tn_scale_le (D := B) (N := A) (y := l) (x := 0)
      (z := (-τ).toNat + ((l : Int) + τ).toNat) (t := τ.toNat + (-((l : Int) + τ)).toNat)
      (by rw [Nat.pow_zero, Nat.mul_one]; exact b1) (by omega)
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; exact this
  · have := tn_scale_lt (N := A) (D := B) (x := 0) (y := l + 1)
      (t := τ.toNat + (-((l : Int) + τ + 1)).toNat) (z := (-τ).toNat + ((l : Int) + τ + 1).toNat)
      (by rw [Nat.pow_zero, Nat.mul_one]; exact b2) (by omega)
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; exact this

/-- `A·2^τ / B` with `A < B` has its leading digit below `τ`. -/
theorem frr_tnLog_lt {A B : Nat} (hA : 0 < A) (hB : 0 < B) (hAB : A < B) (τ : Int) :
    tnLog (A * 2 ^ τ.toNat) (B * 2 ^ (-τ).toNat) + 1 ≤ τ := by
  obtain ⟨s1, -⟩ := tnLog_spec (Nat.mul_pos hA (Nat.two_pow_pos τ.toNat))
    (Nat.mul_pos hB (Nat.two_pow_pos (-τ).toNat))
  generalize tnLog (A * 2 ^ τ.toNat) (B * 2 ^ (-τ).toNat) = k at s1
  apply Int.not_lt.1
  intro hk
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add] at s1
  have := tn_scale_le (z := 0) (t := 0) s1 (by omega)
  omega

/-- **`roundWithAccuracy` at a rational.** At the integer part of `A / B` with the accuracy of its
fraction and an exponent `τ` at most `t`, the exponent of the last digit of `A·2^τ / B` (`tnLog`,
not below the format's smallest), the result is that rational rounded: the significand is the
integer `n` nearest `A·2^τ / (B·2^t)`, a tie to the even one; a zero at `n = 0`, `2^(p−1)` at
`t + 1` at `n = 2^p`, `n` at `t` otherwise. -/
theorem frr_rwa_tn (s : Format) (sg : Sign) {A B : Nat} (τ : Int) (hA : 0 < A) (hB : 0 < B)
    {t : Int}
    (ht : t = max (tnLog (A * 2 ^ τ.toNat) (B * 2 ^ (-τ).toNat) + 1 - s.mantissaBits) s.minExponent)
    (hτ : τ ≤ t) :
    ∃ n, tnNearInt true (A * 2 ^ τ.toNat * 2 ^ (-t).toNat) (B * 2 ^ (-τ).toNat * 2 ^ t.toNat) = some n ∧
      roundWithAccuracy s sg (A / B) τ (accuracyOfFraction (A % B) B) =
        if n = 2 ^ s.mantissaBits then fnrOut sg (2 ^ (s.mantissaBits - 1)) (t + 1)
        else fnrOut sg n t := by
  have hp1 : 1 ≤ s.mantissaBits := by rw [fu_mantissaBits]; omega
  have hT : ∀ x, s.targetExponent x = max (x - s.mantissaBits) s.minExponent := fun _ => rfl
  have htg : s.targetExponent (totalExponent (A / B) τ) = t := by
    rw [hT]; unfold totalExponent
    by_cases hAB : B ≤ A
    · rw [ht, frr_tnLog_div hB hAB]; omega
    · have hk := frr_tnLog_lt hA hB (by omega) τ
      rw [Nat.div_eq_of_lt (by omega), Nat.log2_zero]
      omega
  rw [frr_rwa s sg A B τ hB]
  dsimp only
  rw [htg]
  have hV : 0 < B * 2 ^ (t - τ).toNat := Nat.mul_pos hB (Nat.two_pow_pos _)
  have hn := frr_rounded A (B * 2 ^ (t - τ).toNat) hV
  generalize (frrEm A (B * 2 ^ (t - τ).toNat)).roundedMantissa = n at hn ⊢
  have he : τ + ((t - τ).toNat : Int) = t := by omega
  rw [he]
  have hscale : tnNearInt true (A * 2 ^ τ.toNat * 2 ^ (-t).toNat) (B * 2 ^ (-τ).toNat * 2 ^ t.toNat) =
      tnNearInt true A (B * 2 ^ (t - τ).toNat) := by
    have e1 : A * 2 ^ τ.toNat * 2 ^ (-t).toNat = A * 2 ^ (τ.toNat + (-t).toNat) := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
    have e2 : B * 2 ^ (-τ).toNat * 2 ^ t.toNat =
        B * 2 ^ (t - τ).toNat * 2 ^ (τ.toNat + (-t).toNat) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
    rw [e1, e2, tnNearInt_scale _ _ _ (Nat.two_pow_pos _)]
  refine ⟨n, hscale.trans hn, ?_⟩
  -- `n ≤ 2^p`: `A / B` is below `2^p` units of the last digit
  have hnp : n ≤ 2 ^ s.mantissaBits := by
    obtain ⟨s1, -, -⟩ := tnNearInt_spec hV hn
    have hlt : A < 2 ^ s.mantissaBits * (B * 2 ^ (t - τ).toNat) := by
      have l2 := Nat.lt_log2_self (n := A / B)
      have b2 : A < B * 2 ^ ((A / B).log2 + 1) := by
        have := (Nat.div_lt_iff_lt_mul hB).1 l2; rwa [Nat.mul_comm] at this
      have hge : ((A / B).log2 : Int) + 1 + τ - s.mantissaBits ≤ t := by
        rw [← htg, hT]; unfold totalExponent; exact Int.le_max_left ..
      calc A < B * 2 ^ ((A / B).log2 + 1) := b2
        _ ≤ B * 2 ^ (s.mantissaBits + (t - τ).toNat) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = _ := by rw [Nat.pow_add]; ac_rfl
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_ge
    intro hge
    have := Nat.mul_le_mul_right (B * 2 ^ (t - τ).toNat) hge
    rw [Nat.succ_mul] at this
    generalize 2 ^ s.mantissaBits * (B * 2 ^ (t - τ).toNat) = X at *
    generalize n * (B * 2 ^ (t - τ).toNat) = Y at *
    generalize B * 2 ^ (t - τ).toNat = J at *
    omega
  have hmin : s.minExponent ≤ t := by rw [ht]; exact Int.le_max_right ..
  exact frr_tail s sg hmin hnp

/-! ## Value-invariance -/

/-- `tnLog` depends only on the rational `N / D`. -/
theorem frr_tnLog_congr {N D N' D' : Nat} (hN : 0 < N) (hD : 0 < D) (hN' : 0 < N') (hD' : 0 < D')
    (h : N * D' = N' * D) : tnLog N D = tnLog N' D' := by
  obtain ⟨s1, s2⟩ := tnLog_spec hN' hD'
  generalize tnLog N' D' = k at s1 s2
  apply frr_tnLog_eq hN hD k
  · refine Nat.le_of_mul_le_mul_left (?_ : D' * _ ≤ D' * _) hD'
    calc D' * (D * 2 ^ k.toNat) = D' * 2 ^ k.toNat * D := by ac_rfl
      _ ≤ N' * 2 ^ (-k).toNat * D := Nat.mul_le_mul_right _ s1
      _ = N' * D * 2 ^ (-k).toNat := by ac_rfl
      _ = D' * (N * 2 ^ (-k).toNat) := by rw [← h]; ac_rfl
  · apply Nat.lt_of_mul_lt_mul_left (a := D')
    calc D' * (N * 2 ^ (-(k + 1)).toNat) = N * D' * 2 ^ (-(k + 1)).toNat := by ac_rfl
      _ = N' * 2 ^ (-(k + 1)).toNat * D := by rw [h]; ac_rfl
      _ < D' * 2 ^ (k + 1).toNat * D := (Nat.mul_lt_mul_right hD).2 s2
      _ = D' * (D * 2 ^ (k + 1).toNat) := by ac_rfl

/-- The integer nearest a rational depends only on the rational. -/
theorem frr_nearInt_congr (ev : Bool) {X Y X' Y' : Nat} (hY : 0 < Y) (hY' : 0 < Y')
    (h : X * Y' = X' * Y) : tnNearInt ev X Y = tnNearInt ev X' Y' := by
  rw [← tnNearInt_scale ev X Y hY', ← tnNearInt_scale ev X' Y' hY, h, Nat.mul_comm Y Y']

/-- An integer nearest a rational of at most a half is 0. -/
theorem frr_nearInt_zero {X Y n : Nat} (hY : 0 < Y) (h : tnNearInt true X Y = some n)
    (hle : 2 * X ≤ Y) : n = 0 := by
  obtain ⟨s1, -, s3⟩ := tnNearInt_spec hY h
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact h0
  · exfalso
    have h1 : Y ≤ n * Y := Nat.le_mul_of_pos_left Y h0
    have h2 : 2 ≤ n := by
      have := (s3 (Or.inl (by omega))).2
      omega
    have h3 := Nat.mul_le_mul_right Y h2
    omega

/-! ## Division -/

/-- The estimate `divCore` starts from, the difference of the two total exponents, is at most one
above the leading digit of the quotient. -/
theorem frr_div_log {m₁ m₂ : Nat} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (e₁ e₂ : Int) :
    totalExponent m₁ e₁ - totalExponent m₂ e₂ ≤
      tnLog (m₁ * 2 ^ (e₁ - min e₁ e₂).toNat) (m₂ * 2 ^ (e₂ - min e₁ e₂).toNat) + 1 := by
  obtain ⟨-, s2⟩ := tnLog_spec (Nat.mul_pos h₁ (Nat.two_pow_pos (e₁ - min e₁ e₂).toNat))
    (Nat.mul_pos h₂ (Nat.two_pow_pos (e₂ - min e₁ e₂).toNat))
  generalize tnLog (m₁ * 2 ^ (e₁ - min e₁ e₂).toNat) (m₂ * 2 ^ (e₂ - min e₁ e₂).toNat) = k at s2
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add] at s2
  have a1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 h₁)
  have b2 := Nat.lt_log2_self (n := m₂)
  generalize hX : (e₁ - min e₁ e₂).toNat + (-(k + 1)).toNat = X at s2
  generalize hY : (e₂ - min e₁ e₂).toNat + (k + 1).toNat = Y at s2
  have c : 2 ^ (m₁.log2 + X) < 2 ^ (m₂.log2 + 1 + Y) := by
    rw [Nat.pow_add, Nat.pow_add]
    calc 2 ^ m₁.log2 * 2 ^ X ≤ m₁ * 2 ^ X := Nat.mul_le_mul_right _ a1
      _ < m₂ * 2 ^ Y := s2
      _ < 2 ^ (m₂.log2 + 1) * 2 ^ Y := (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 b2
  have c' := (Nat.pow_lt_pow_iff_right (by decide)).1 c
  unfold totalExponent
  omega

/-- **`div` at two finite data is the exact quotient rounded.** With `N / D` the quotient
`m₁·2^e₁ / (m₂·2^e₂)` (both scaled to the smaller exponent) and `t` the exponent of its last digit
(not below the format's smallest), the significand is the integer `n` nearest `N / (D·2^t)`, a tie
to the even one: a zero at `n = 0`, `2^(p−1)` at `t + 1` at `n = 2^p`, `n` at `t` otherwise. -/
theorem frr_div (s : Format) (s₁ s₂ : Sign) {m₁ m₂ : Nat} (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    {t : Int}
    (ht : t = max (tnLog (m₁ * 2 ^ (e₁ - min e₁ e₂).toNat) (m₂ * 2 ^ (e₂ - min e₁ e₂).toNat) + 1 -
      s.mantissaBits) s.minExponent) :
    ∃ n, tnNearInt true (m₁ * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (-t).toNat)
        (m₂ * 2 ^ (e₂ - min e₁ e₂).toNat * 2 ^ t.toNat) = some n ∧
      div s (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) =
        if n = 2 ^ s.mantissaBits then fnrOut (s₁ / s₂) (2 ^ (s.mantissaBits - 1)) (t + 1)
        else fnrOut (s₁ / s₂) n t := by
  generalize hτ : min (e₁ - e₂) (s.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂)) = τ
  have hdiv : div s (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) =
      roundWithAccuracy s (s₁ / s₂) (m₁ * 2 ^ (e₁ - e₂ - τ).toNat / m₂) τ
        (accuracyOfFraction (m₁ * 2 ^ (e₁ - e₂ - τ).toNat % m₂) m₂) := by
    rw [← hτ, ← Nat.shiftLeft_eq]; rfl
  have hA : 0 < m₁ * 2 ^ (e₁ - e₂ - τ).toNat := Nat.mul_pos h₁ (Nat.two_pow_pos _)
  have hτle : τ ≤ e₁ - e₂ := hτ ▸ Int.min_le_left ..
  have hcross : m₁ * 2 ^ (e₁ - e₂ - τ).toNat * 2 ^ τ.toNat * (m₂ * 2 ^ (e₂ - min e₁ e₂).toNat) =
      m₁ * 2 ^ (e₁ - min e₁ e₂).toNat * (m₂ * 2 ^ (-τ).toNat) := by
    have hx : (e₁ - e₂ - τ).toNat + τ.toNat + (e₂ - min e₁ e₂).toNat =
        (e₁ - min e₁ e₂).toNat + (-τ).toNat := by omega
    calc _ = m₁ * m₂ * 2 ^ ((e₁ - e₂ - τ).toNat + τ.toNat + (e₂ - min e₁ e₂).toNat) := by
          rw [Nat.pow_add, Nat.pow_add]; ac_rfl
      _ = m₁ * m₂ * 2 ^ ((e₁ - min e₁ e₂).toNat + (-τ).toNat) := by rw [hx]
      _ = _ := by rw [Nat.pow_add]; ac_rfl
  have hND := Nat.mul_pos h₁ (Nat.two_pow_pos (e₁ - min e₁ e₂).toNat)
  have hDD := Nat.mul_pos h₂ (Nat.two_pow_pos (e₂ - min e₁ e₂).toNat)
  have hlog := frr_tnLog_congr (Nat.mul_pos hA (Nat.two_pow_pos τ.toNat))
    (Nat.mul_pos h₂ (Nat.two_pow_pos (-τ).toNat)) hND hDD hcross
  have hτt : τ ≤ t := by
    have := frr_div_log h₁ h₂ e₁ e₂
    rw [ht, ← hτ]; unfold Format.targetExponent; omega
  obtain ⟨n, hn, hr⟩ := frr_rwa_tn s (s₁ / s₂) τ hA h₂ (t := t) (by rw [hlog]; exact ht) hτt
  refine ⟨n, ?_, by rw [hdiv]; exact hr⟩
  rw [← hn]
  apply frr_nearInt_congr true (Nat.mul_pos hDD (Nat.two_pow_pos _))
    (Nat.mul_pos (Nat.mul_pos h₂ (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
  calc m₁ * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ (-t).toNat * (m₂ * 2 ^ (-τ).toNat * 2 ^ t.toNat)
      = m₁ * 2 ^ (e₁ - min e₁ e₂).toNat * (m₂ * 2 ^ (-τ).toNat) * (2 ^ (-t).toNat * 2 ^ t.toNat) := by
        ac_rfl
    _ = m₁ * 2 ^ (e₁ - e₂ - τ).toNat * 2 ^ τ.toNat * (m₂ * 2 ^ (e₂ - min e₁ e₂).toNat) *
          (2 ^ (-t).toNat * 2 ^ t.toNat) := by rw [hcross]
    _ = _ := by ac_rfl

/-! ## `quot?` is `tnQuot?` -/

theorem frr_natAbs_apply (sg : Sign) (m : Nat) : (sg.apply (m : Int)).natAbs = m := by
  cases sg <;> simp [Sign.apply]

theorem frr_apply_ne (sg : Sign) {m : Nat} (h : 0 < m) : sg.apply (m : Int) ≠ 0 := by
  cases sg <;> simp [Sign.apply] <;> omega

/-- The sign `tnQuot?` gives the quotient is the sign `div` gives it. -/
theorem frr_sign_div (s₁ s₂ : Sign) {m₁ m₂ : Nat} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    (if decide (s₁.apply (m₁ : Int) < 0) == decide (s₂.apply (m₂ : Int) < 0) then Sign.positive
      else .negative) = s₁ / s₂ := by
  cases s₁ <;> cases s₂ <;>
    simp [Sign.apply, h₁, h₂] <;> rfl

/-- `tnRound` at a format with `p ≥ 2`: the exponent of its last digit is the `t` of `frr_div`. -/
theorem frr_tnRound {p e : Nat} {s : Format} (hs : spec? p e = some s) (sg : Sign) {N D n : Nat}
    {t : Int} (ht : t = max (tnLog N D + 1 - s.mantissaBits) s.minExponent)
    (hn : tnNearInt true (N * 2 ^ (-t).toNat) (D * 2 ^ t.toNat) = some n) :
    tnRound p e sg N D = if n = 2 ^ p then tnMk? p e sg (2 ^ (p - 1)) (t + 1) else tnMk? p e sg n t := by
  obtain ⟨hp, -, -, hpb, -, -, hmin⟩ := fnr_format hs
  unfold tnRound
  dsimp only
  have hq : max (tnLog N D - ((p - 1 : Nat) : Int)) (1 - (shift p e : Int)) = t := by
    rw [ht, hpb, hmin]; omega
  rw [hq, decide_eq_true hp, hn, Option.bind_some]

/-- The match of `quotNearest?` and of `nearest?` on the closed form gives what `tnMk?` gives, where that
is a value or the significand is 0. -/
theorem frr_keep_tn {p e : Nat} (hp : 1 ≤ p) (sg : Sign) {n : Nat} {t : Int}
    (h : (if n = 2 ^ p then tnMk? p e sg (2 ^ (p - 1)) (t + 1) else tnMk? p e sg n t).isSome = true ∨
      n = 0) :
    (match (if n = 2 ^ p then fnrOut sg (2 ^ (p - 1)) (t + 1) else fnrOut sg n t) with
      | .finite sg' m' e' h' => some (UnpackedFloat.finite sg' m' e' h')
      | _ => none) = if n = 2 ^ p then tnMk? p e sg (2 ^ (p - 1)) (t + 1) else tnMk? p e sg n t := by
  rcases h with h | rfl
  · by_cases hc : n = 2 ^ p
    · simp only [hc, ↓reduceIte] at h ⊢
      exact fnr_mk h
    · simp only [hc, ↓reduceIte] at h ⊢
      exact fnr_mk h
  · have hp2 := tn_two_le_pow hp
    simp only [show ¬ (0 = 2 ^ p) by omega, ↓reduceIte]
    unfold fnrOut tnMk?
    simp

/-- A rational `N / D` at most half the smallest positive datum (`N·2^shift ≤ D`) has the integer
0 nearest `N / (D·2^t)` at every exponent `t ≥ 1 − shift`. -/
theorem frr_below_half {p e N D n : Nat} {t : Int} (hD : 0 < D) (hS : 1 ≤ shift p e)
    (ht : 1 - (shift p e : Int) ≤ t) (hlo : N * 2 ^ shift p e ≤ D)
    (hn : tnNearInt true (N * 2 ^ (-t).toNat) (D * 2 ^ t.toNat) = some n) : n = 0 := by
  apply frr_nearInt_zero (Nat.mul_pos hD (Nat.two_pow_pos _)) hn
  calc 2 * (N * 2 ^ (-t).toNat) = N * 2 ^ ((-t).toNat + 1) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ N * 2 ^ (shift p e + t.toNat) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = N * 2 ^ shift p e * 2 ^ t.toNat := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ D * 2 ^ t.toNat := Nat.mul_le_mul_right _ hlo

/-- **At a format with `p ≥ 2` and `e ≥ 2`, `quotNearest?` is `tnQuotNearest?`**: the two give the same datum, or
both none, at every pair of operands. -/
theorem quotNearest?_eq_tn {p e : Nat} {s : Format} (hs : spec? p e = some s) (u v : UnpackedFloat) :
    quotNearest? s u v = tnQuotNearest? p e u v := by
  obtain ⟨hp, he, hw, hpb, hsh, hE, hmin⟩ := fnr_format hs
  obtain ⟨M, Q, hMQ, hMQ'⟩ := fnr_max hs
  cases u <;> cases v
  all_goals first
    | (unfold quotNearest? tnQuotNearest?; rw [hMQ, hMQ']; simp [exact]; done)
    | skip
  rename_i s₁ m₁ e₁ h₁ s₂ m₂ e₂ h₂
  have hu : exact (.finite s₁ m₁ e₁ h₁) = some (s₁.apply (m₁ : Int), e₁) := rfl
  have hv : exact (.finite s₂ m₂ e₂ h₂) = some (s₂.apply (m₂ : Int), e₂) := rfl
  have ha0 := frr_apply_ne s₁ h₁
  have hb0 := frr_apply_ne s₂ h₂
  by_cases hg : cmpScaled (s₁.apply (m₁ : Int)).natAbs e₁ (M * (s₂.apply (m₂ : Int)).natAbs) (Q + e₂) ≠ .gt
  case neg =>
    unfold quotNearest? tnQuotNearest?
    rw [hu, hv, hMQ, hMQ']
    simp only [hg, and_false, ↓reduceIte]
  have hT : tnQuotNearest? p e (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) =
      tnRound p e (s₁ / s₂) (m₁ * 2 ^ (e₁ - min e₁ e₂).toNat) (m₂ * 2 ^ (e₂ - min e₁ e₂).toNat) := by
    unfold tnQuotNearest?
    rw [hu, hv, hMQ']
    simp only [ne_eq, ha0, hb0, not_false_eq_true, hg, and_self, ↓reduceIte]
    rw [frr_sign_div s₁ s₂ h₁ h₂, frr_natAbs_apply, frr_natAbs_apply]
  have hQ : quotNearest? s (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) =
      (match UnpackedFloat.div s (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) with
        | .finite sg' m' e' h' => some (UnpackedFloat.finite sg' m' e' h')
        | _ => none) := by
    unfold quotNearest?
    rw [hu, hv, hMQ]
    simp only [ne_eq, ha0, hb0, not_false_eq_true, hg, and_self, ↓reduceIte]
    rfl
  obtain ⟨n, hn, hd⟩ := frr_div s s₁ s₂ e₁ e₂ h₁ h₂ rfl
  have hR := frr_tnRound hs (s₁ / s₂) rfl hn
  rw [hQ, hT, hd, hR, hpb]
  apply frr_keep_tn (by omega)
  by_cases hlo : (s₂.apply (m₂ : Int)).natAbs * 2 ^ (e₂ - min e₁ e₂).toNat <
      (s₁.apply (m₁ : Int)).natAbs * 2 ^ (e₁ - min e₁ e₂).toNat * 2 ^ shift p e
  · left
    have hsome := tnQuotNearest?_isSome (by omega) (by omega) hu hv hb0 hMQ' hg hlo (fun h1 => by omega)
    rw [hT, hR, hpb] at hsome
    exact hsome
  · right
    rw [frr_natAbs_apply, frr_natAbs_apply] at hlo
    exact frr_below_half (p := p) (e := e) (Nat.mul_pos h₂ (Nat.two_pow_pos _)) (by omega)
      (by rw [← hmin]; exact Int.le_max_right ..) (Nat.le_of_not_lt hlo) hn

/-- **`quotNearest?` rounds to the nearest datum of the format, a tie to the even significand**
(`p ≥ 2`, `e ≥ 2`). For finite operands `a·2^qa` and `b·2^qb`, a result of `quotNearest?` is a finite
datum `m·2^q` of the format `s`, negative where the two signs differ; no zero or finite datum `d` of
the format is nearer the quotient; and where a datum of another value is as near, `m` is even.
The quotient is `N / D` for `N = |a|·2^(qa − min qa qb)` and `D = |b|·2^(qb − min qa qb)`;
magnitudes are counted in units of `2^(−shift)` (`tnMag`), and the distance of `N / D` from a
magnitude of `w` units is `tnGap (N·2^shift) (w·D)`, in units of `2^(−shift) / D`. -/
theorem quotNearest?_nearest {p e : Nat} {s : Format} (hs : spec? p e = some s) {u v r : UnpackedFloat}
    {a qa b qb : Int} (hu : exact u = some (a, qa)) (hv : exact v = some (b, qb))
    (h : quotNearest? s u v = some r) :
    ∃ m q hm, r = .finite (if decide (a < 0) == decide (b < 0) then .positive else .negative) m q hm ∧
      Datum s r ∧
      ∀ d w, Datum s d → tnMag p e d = some w →
        tnGap (a.natAbs * 2 ^ (qa - min qa qb).toNat * 2 ^ shift p e)
            (m * 2 ^ (q + (shift p e : Int)).toNat * (b.natAbs * 2 ^ (qb - min qa qb).toNat)) ≤
          tnGap (a.natAbs * 2 ^ (qa - min qa qb).toNat * 2 ^ shift p e)
            (w * (b.natAbs * 2 ^ (qb - min qa qb).toNat)) ∧
        (tnGap (a.natAbs * 2 ^ (qa - min qa qb).toNat * 2 ^ shift p e)
            (m * 2 ^ (q + (shift p e : Int)).toNat * (b.natAbs * 2 ^ (qb - min qa qb).toNat)) =
            tnGap (a.natAbs * 2 ^ (qa - min qa qb).toNat * 2 ^ shift p e)
              (w * (b.natAbs * 2 ^ (qb - min qa qb).toNat)) →
          w ≠ m * 2 ^ (q + (shift p e : Int)).toNat → m % 2 = 0) := by
  obtain ⟨hp, -⟩ := fnr_format hs
  obtain ⟨M, Q, -, hMQ'⟩ := fnr_max hs
  rw [quotNearest?_eq_tn hs] at h
  have hd := (fnr_datum_iff hs r).1 (tnQuotNearest?_datum h)
  unfold tnQuotNearest? at h
  rw [hu, hv, hMQ'] at h
  dsimp only at h
  split at h
  · rename_i hg
    have hN : 0 < a.natAbs * 2 ^ (qa - min qa qb).toNat :=
      Nat.mul_pos (Int.natAbs_pos.2 hg.1) (Nat.two_pow_pos _)
    have hD : 0 < b.natAbs * 2 ^ (qb - min qa qb).toNat :=
      Nat.mul_pos (Int.natAbs_pos.2 hg.2.1) (Nat.two_pow_pos _)
    obtain ⟨m, q', hm, rfl, hnear⟩ := tnRound_nearest (by omega) hN hD h
    exact ⟨m, q', hm, rfl, hd, fun d w hdd hw => hnear d w ((fnr_datum_iff hs d).2 hdd) hw⟩
  · cases h

/-- **At a format with `p ≥ 2` and `e ≥ 2`, `quot?` is `tnQuot?`**: both keep the same rounded
quotient (`quotNearest?_eq_tn`) where it is the quotient itself (`quotExact`). -/
theorem quot?_eq_tn {p e : Nat} {s : Format} (hs : spec? p e = some s) (u v : UnpackedFloat) :
    quot? s u v = tnQuot? p e u v := by
  unfold quot? tnQuot?
  rw [quotNearest?_eq_tn hs]

/-- A result of `quot?` is one of `quotNearest?` (`quotNearest?_nearest`): a finite datum of the
format, none nearer the quotient, of even significand at a tie; being the quotient itself, it is
the quotient. -/
theorem quot?_nearest {p e : Nat} {s : Format} (hs : spec? p e = some s) {u v r : UnpackedFloat}
    {a qa b qb : Int} (hu : exact u = some (a, qa)) (hv : exact v = some (b, qb))
    (h : quot? s u v = some r) :
    ∃ m q hm, r = .finite (if decide (a < 0) == decide (b < 0) then .positive else .negative) m q hm ∧
      Datum s r ∧
      ∀ d w, Datum s d → tnMag p e d = some w →
        tnGap (a.natAbs * 2 ^ (qa - min qa qb).toNat * 2 ^ shift p e)
            (m * 2 ^ (q + (shift p e : Int)).toNat * (b.natAbs * 2 ^ (qb - min qa qb).toNat)) ≤
          tnGap (a.natAbs * 2 ^ (qa - min qa qb).toNat * 2 ^ shift p e)
            (w * (b.natAbs * 2 ^ (qb - min qa qb).toNat)) ∧
        (tnGap (a.natAbs * 2 ^ (qa - min qa qb).toNat * 2 ^ shift p e)
            (m * 2 ^ (q + (shift p e : Int)).toNat * (b.natAbs * 2 ^ (qb - min qa qb).toNat)) =
            tnGap (a.natAbs * 2 ^ (qa - min qa qb).toNat * 2 ^ shift p e)
              (w * (b.natAbs * 2 ^ (qb - min qa qb).toNat)) →
          w ≠ m * 2 ^ (q + (shift p e : Int)).toNat → m % 2 = 0) :=
  quotNearest?_nearest hs hu hv (Option.filter_eq_some_iff.1 h).1

/-! ## A decimal literal -/

/-- `ofScientific` at a nonzero `m·10^x` with a finite result: the rational `N / D`
(`N = m·10^x`, `D = 10^(−x)`, each where its exponent is positive) rounded in closed form, as in
`frr_div`. Where `x ≥ 0` it is an exact product rounded, where `x < 0` a quotient (`div`). -/
theorem frr_ofSci (s : Format) {m : Nat} {x : Int} (hm : 0 < m) {sg : Sign} {M' : Nat} {Q' : Int}
    {hh : 0 < M'} (hf : UnpackedFloat.ofScientific s m x = .finite sg M' Q' hh) {t : Int}
    (ht : t = max (tnLog (m * 10 ^ x.toNat) (10 ^ (-x).toNat) + 1 - s.mantissaBits) s.minExponent) :
    ∃ n, tnNearInt true (m * 10 ^ x.toNat * 2 ^ (-t).toNat) (10 ^ (-x).toNat * 2 ^ t.toNat) = some n ∧
      UnpackedFloat.ofScientific s m x =
        if n = 2 ^ s.mantissaBits then fnrOut .positive (2 ^ (s.mantissaBits - 1)) (t + 1)
        else fnrOut .positive n t := by
  have hm0 : ¬ m = 0 := by omega
  have h10 : ∀ k, 0 < 10 ^ k := fun k => Nat.pow_pos (by decide)
  by_cases h1 : x > 2 ^ s.exponentBits
  · simp [UnpackedFloat.ofScientific, hm0, h1] at hf
  by_cases h2 : x < -((2 ^ s.exponentBits : Int) + m.log2)
  · simp [UnpackedFloat.ofScientific, hm0, h1, h2] at hf
  clear hf
  by_cases h3 : 0 ≤ x
  · -- an exact product
    have hx : (-x).toNat = 0 := by omega
    have hp1 : 1 ≤ s.mantissaBits := by rw [fu_mantissaBits]; omega
    have hos : UnpackedFloat.ofScientific s m x = roundWithAccuracy s (Sign.positive * Sign.positive)
        (m * 2 ^ s.mantissaBits * 10 ^ x.toNat / 1) (-(s.mantissaBits : Int) + 0)
        (accuracyOfFraction (m * 2 ^ s.mantissaBits * 10 ^ x.toNat % 1) 1) := by
      unfold UnpackedFloat.ofScientific
      rw [dite_eq_right hm0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, Nat.div_one, Nat.mod_one, ← Nat.shiftLeft_eq]
      rfl
    have hA : 0 < m * 2 ^ s.mantissaBits * 10 ^ x.toNat := Nat.mul_pos (Nat.mul_pos hm (Nat.two_pow_pos _)) (h10 _)
    have e1 : (-(s.mantissaBits : Int) + 0).toNat = 0 := by omega
    have e2 : (-(-(s.mantissaBits : Int) + 0)).toNat = s.mantissaBits := by omega
    have hcross : m * 2 ^ s.mantissaBits * 10 ^ x.toNat * 2 ^ (-(s.mantissaBits : Int) + 0).toNat *
        10 ^ (-x).toNat = m * 10 ^ x.toNat * (1 * 2 ^ (-(-(s.mantissaBits : Int) + 0)).toNat) := by
      rw [e1, e2, hx]; simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]; ac_rfl
    have hlog := frr_tnLog_congr (Nat.mul_pos hA (Nat.two_pow_pos _)) (Nat.mul_pos Nat.one_pos (Nat.two_pow_pos _))
      (Nat.mul_pos hm (h10 _)) (h10 _) hcross
    have hk : 0 ≤ tnLog (m * 10 ^ x.toNat) (10 ^ (-x).toNat) := by
      rw [hx, Nat.pow_zero]
      obtain ⟨-, s2⟩ := tnLog_spec (Nat.mul_pos hm (h10 x.toNat)) Nat.one_pos
      apply Int.not_lt.1
      intro hk
      rw [Nat.one_mul, show (tnLog (m * 10 ^ x.toNat) 1 + 1).toNat = 0 by omega, Nat.pow_zero] at s2
      have : 1 ≤ m * 10 ^ x.toNat * 2 ^ (-(tnLog (m * 10 ^ x.toNat) 1 + 1)).toNat :=
        Nat.mul_pos (Nat.mul_pos hm (h10 _)) (Nat.two_pow_pos _)
      omega
    obtain ⟨n, hn, hr⟩ := frr_rwa_tn s (Sign.positive * Sign.positive) (-(s.mantissaBits : Int) + 0) hA
      Nat.one_pos (t := t) (by rw [hlog]; exact ht) (by rw [ht]; omega)
    refine ⟨n, ?_, by rw [hos]; exact hr⟩
    rw [← hn]
    apply frr_nearInt_congr true (Nat.mul_pos (h10 _) (Nat.two_pow_pos _))
      (Nat.mul_pos (Nat.mul_pos Nat.one_pos (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
    rw [e1, e2, hx]; simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]; ac_rfl
  · -- a quotient
    have hx : x.toNat = 0 := by omega
    have hos : UnpackedFloat.ofScientific s m x = div s (.finite .positive m 0 hm) (.finite .positive (10 ^ (-x).toNat) 0 (h10 _)) := by
      unfold UnpackedFloat.ofScientific
      rw [dite_eq_right hm0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    have e0 : ((0 : Int) - min 0 0).toNat = 0 := rfl
    obtain ⟨n, hn, hr⟩ := frr_div s .positive .positive (0 : Int) 0 hm (h10 (-x).toNat) (t := t)
      (by rw [e0, ht, hx]; simp only [Nat.pow_zero, Nat.mul_one])
    rw [e0] at hn
    refine ⟨n, ?_, by rw [hos]; exact hr⟩
    rw [hx]; simpa only [Nat.pow_zero, Nat.mul_one] using hn

/-- The guard of `ofDecimal?`: where `m·10^x` is at most the largest finite datum `M·2^Q`
(`cmpDec m x M Q` is not `.gt`), `N·2^shift ≤ W·D` for `N = m·10^x`, `D = 10^(−x)` and `W` the
largest datum's magnitude in units of `2^(−shift)` (`tnMag`): the upper bound of
`tnRound_isSome`. -/
theorem frr_dec_guard {p e m M : Nat} {x Q : Int} (hQ : 1 ≤ Q + (shift p e : Int))
    (h : cmpDec m x M Q ≠ .gt) :
    m * 10 ^ x.toNat * 2 ^ shift p e ≤ M * 2 ^ (Q + (shift p e : Int)).toNat * 10 ^ (-x).toNat := by
  unfold cmpDec at h
  have hle : m * 10 ^ x.toNat * 2 ^ (-Q).toNat ≤ M * 2 ^ Q.toNat * 10 ^ (-x).toNat :=
    Nat.not_lt.1 (fun hc => h (Nat.compare_eq_gt.2 hc))
  have hle' : m * 10 ^ x.toNat * 2 ^ (-Q).toNat ≤ M * 10 ^ (-x).toNat * 2 ^ Q.toNat := by
    rw [Nat.mul_right_comm M]; exact hle
  have := tn_scale_le (z := shift p e) (t := (Q + (shift p e : Int)).toNat) hle' (by omega)
  calc m * 10 ^ x.toNat * 2 ^ shift p e ≤ M * 10 ^ (-x).toNat * 2 ^ (Q + (shift p e : Int)).toNat := this
    _ = _ := Nat.mul_right_comm ..

/-- **`ofDecimal?` rounds to the nearest datum of the format, a tie to the even significand**
(`p ≥ 2`, `e ≥ 2`). At a nonzero decimal `m·10^x`, a result of `ofDecimal? s s' m x` is a positive
finite datum `m'·2^q` of the format `s`; no zero or finite datum `d` of the format is nearer
`m·10^x`; and where a datum of another value is as near, `m'` is even. `m·10^x` is `N / D` for
`N = m·10^x⁺` and `D = 10^((−x)⁺)`; magnitudes are counted in units of `2^(−shift)` (`tnMag`), and
the distance of `N / D` from a magnitude of `w` units is `tnGap (N·2^shift) (w·D)`. -/
theorem ofDecimal?_nearest {p e : Nat} {s s' : Format} (hs : spec? p e = some s) {m : Nat} {x : Int}
    {u : UnpackedFloat} (hm : 0 < m) (h : ofDecimal? s s' m x = some u) :
    ∃ m' q hm', u = .finite .positive m' q hm' ∧ Datum s u ∧
      ∀ d w, Datum s d → tnMag p e d = some w →
        tnGap (m * 10 ^ x.toNat * 2 ^ shift p e) (m' * 2 ^ (q + (shift p e : Int)).toNat * 10 ^ (-x).toNat) ≤
          tnGap (m * 10 ^ x.toNat * 2 ^ shift p e) (w * 10 ^ (-x).toNat) ∧
        (tnGap (m * 10 ^ x.toNat * 2 ^ shift p e) (m' * 2 ^ (q + (shift p e : Int)).toNat * 10 ^ (-x).toNat) =
            tnGap (m * 10 ^ x.toNat * 2 ^ shift p e) (w * 10 ^ (-x).toNat) →
          w ≠ m' * 2 ^ (q + (shift p e : Int)).toNat → m' % 2 = 0) := by
  obtain ⟨hp, he, hw, hpb, hsh, hE, hmin⟩ := fnr_format hs
  obtain ⟨M, Q, hMQ, hMQ'⟩ := fnr_max hs
  have h10 : ∀ k, 0 < 10 ^ k := fun k => Nat.pow_pos (by decide)
  have hN : 0 < m * 10 ^ x.toNat := Nat.mul_pos hm (h10 _)
  -- the rounding `ofScientific` gives is finite, and the value is at most the largest datum
  have hm0 : ¬ m = 0 := by omega
  unfold ofDecimal? at h
  rw [ite_eq_right hm0, hMQ] at h
  generalize hf : UnpackedFloat.ofScientific s m x = r0 at h
  cases r0 <;> dsimp only at h <;> try cases h
  rename_i sg M' Q' hh
  split at h
  case isFalse => cases h
  rename_i hg
  cases h
  have hg1 : cmpDec m x M.toNat Q ≠ .gt := by
    intro hc; rw [hc] at hg; simp at hg
  -- the closed form, and `tnRound` at the same rational
  obtain ⟨n, hn, hos⟩ := frr_ofSci s hm hf rfl
  have hR := frr_tnRound hs .positive rfl hn
  obtain ⟨wM, hwM, -⟩ := Option.bind_eq_some_iff.1 hMQ'
  obtain ⟨Mn, q0, hMn, rfl, hq0⟩ := tnMax?_finite_ftw hwM
  have hW : (tnMax? p e).bind (tnMag p e) = some (Mn * 2 ^ (q0 + (shift p e : Int)).toNat) := by
    rw [hwM]; rfl
  rw [hwM] at hMQ'
  simp only [Option.bind_some, exact, Sign.apply, Option.some.injEq, Prod.mk.injEq] at hMQ'
  obtain ⟨rfl, rfl⟩ := hMQ'
  rw [Int.toNat_natCast] at hg1
  have hle := frr_dec_guard hq0 hg1
  have hround : tnRound p e .positive (m * 10 ^ x.toNat) (10 ^ (-x).toNat) = some (.finite sg M' Q' hh) := by
    have hmatch : some (UnpackedFloat.finite sg M' Q' hh) =
        (match UnpackedFloat.ofScientific s m x with
          | .finite sg' m' e' h' => some (UnpackedFloat.finite sg' m' e' h')
          | _ => none) := by rw [hf]
    rw [hmatch, hos, hR, hpb]
    symm
    apply frr_keep_tn (by omega)
    by_cases hlo : 10 ^ (-x).toNat < m * 10 ^ x.toNat * 2 ^ shift p e
    · left
      have := tnRound_isSome (sg := .positive) (by omega) (by omega) (h10 _) hW hle hlo (fun h1 => by omega)
      rw [hR, hpb] at this
      exact this
    · right
      exact frr_below_half (p := p) (e := e) (h10 _) (by omega)
        (by rw [← hmin]; exact Int.le_max_right ..) (Nat.le_of_not_lt hlo) hn
  have hd := (fnr_datum_iff hs _).1 (tnRound_datum hround)
  obtain ⟨m', q', hm', heq, hnear⟩ := tnRound_nearest (by omega) hN (h10 _) hround
  rw [heq] at hd ⊢
  exact ⟨m', q', hm', rfl, hd, fun d w hdd hw => hnear d w ((fnr_datum_iff hs d).2 hdd) hw⟩

/-! ## Square root -/

/-- `roundWithAccuracy` does not lower the exponent. -/
theorem frr_rwa_exp_le (s : Format) (sg : Sign) (M : Nat) (τ : Int) (acc : Accuracy) {sg' : Sign}
    {r : Nat} {e' : Int} {hr : 0 < r} (h : roundWithAccuracy s sg M τ acc = .finite sg' r e' hr) :
    τ ≤ e' := by
  unfold roundWithAccuracy shiftToTargetExponent shiftToExponent at h
  dsimp only at h
  split at h
  · cases h
  · simp only [UnpackedFloat.finite.injEq] at h
    omega

/-- The integer square root of a square. -/
theorem frr_sqrt_sq {n R : Nat} (h : R * R = n) : Nat.sqrt n = R := by
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_succ_sqrt n
  apply Nat.le_antisymm
  · exact Nat.mul_self_le_mul_self_iff.1 (by omega)
  · have := Nat.mul_self_lt_mul_self_iff.1 (show R * R < Nat.succ (Nat.sqrt n) * Nat.succ (Nat.sqrt n) by omega)
    omega

/-- `UnpackedFloat.sqrt` at a positive finite datum: `roundWithAccuracy` at the integer square root
of the operand's significand shifted to the exponent `2τ`. -/
theorem frr_sqrt_form (s : Format) {m : Nat} {q : Int} (hm : 0 < m) :
    ∃ acc, UnpackedFloat.sqrt s (.finite .positive m q hm) =
      roundWithAccuracy s .positive
        (Nat.sqrt (m <<< (q - 2 * min (q.ediv 2) (s.targetExponent ((totalExponent m q + 1).ediv 2))).toNat))
        (min (q.ediv 2) (s.targetExponent ((totalExponent m q + 1).ediv 2))) acc :=
  ⟨_, rfl⟩

/-- Where the shifted significand is the square `R·R`, the root is `R`, exact. -/
theorem frr_sqrt_exact (s : Format) {m : Nat} {q : Int} (hm : 0 < m) {R : Nat}
    (hR : m <<< (q - 2 * min (q.ediv 2) (s.targetExponent ((totalExponent m q + 1).ediv 2))).toNat = R * R) :
    UnpackedFloat.sqrt s (.finite .positive m q hm) =
      roundWithAccuracy s .positive R (min (q.ediv 2) (s.targetExponent ((totalExponent m q + 1).ediv 2)))
        .exact := by
  unfold UnpackedFloat.sqrt sqrtCore
  dsimp only
  rw [hR, frr_sqrt_sq rfl, Nat.sub_self]
  rfl

/-- `round` at an exponent at most the last digit's is `roundWithAccuracy`: nothing to shift left. -/
theorem frr_round_rwa (s : Format) (sg : Sign) (R : Nat) (τ : Int)
    (h : τ ≤ s.targetExponent (totalExponent R τ)) :
    round s sg R τ = roundWithAccuracy s sg R τ .exact := by
  unfold round decreaseExponent
  dsimp only
  rw [show (τ - s.targetExponent (totalExponent R τ)).toNat = 0 by omega, Nat.shiftLeft_zero]
  simp only [Int.natCast_zero, Int.sub_zero]

/-- A result of `sqrt?` at a positive finite datum: `UnpackedFloat.sqrt`'s positive finite result,
kept where its square is the operand. -/
theorem frr_sqrt?_some {s : Format} {m : Nat} {q : Int} {hm : 0 < m} {u : UnpackedFloat}
    (h : sqrt? s (.finite .positive m q hm) = some u) :
    ∃ r e' hr, UnpackedFloat.sqrt s (.finite .positive m q hm) = .finite .positive r e' hr ∧
      cmpScaled ((r * r : Nat) : Int) (2 * e') (m : Int) q = .eq ∧ u = .finite .positive r e' hr := by
  have key : ∀ S : UnpackedFloat,
      (match S with
        | .finite .positive r e h' =>
          if (cmpScaled ((r * r : Nat) : Int) (2 * e) (m : Int) q == .eq) = true then
            some (UnpackedFloat.finite .positive r e h') else none
        | _ => none) = some u →
      ∃ r e' hr, S = .finite .positive r e' hr ∧
        cmpScaled ((r * r : Nat) : Int) (2 * e') (m : Int) q = .eq ∧ u = .finite .positive r e' hr := by
    intro S hS
    cases S with
    | finite sg r e' hr =>
      cases sg with
      | negative => cases hS
      | positive =>
        by_cases hc : (cmpScaled ((r * r : Nat) : Int) (2 * e') (m : Int) q == .eq) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hS
          exact ⟨r, e', hr, rfl, beq_iff_eq.1 hc, hS.symm⟩
        · simp only [hc] at hS
          cases hS
    | _ => cases hS
  exact key _ h

/-- **`sqrt?` gives the root itself, a datum of the format** (`p ≥ 2`, `e ≥ 2`). At a positive
finite datum `m·2^q` of the format `s`, a result of `sqrt?` is a positive finite datum `r·2^q'` of
`s` whose magnitude `V = r·2^(q' + shift)` (in units of `2^(−shift)`, `tnMag`) squares to the
operand's magnitude `m·2^(q + 2·shift)` (in units of `2^(−2·shift)`): it is the exact root, so no
datum is nearer it, and any datum as near is it (a datum of magnitude `w` with `w·w` the operand's
magnitude has `w = V`), so there is no tie. `sqrt?` gives no value at an operand whose root the
format does not hold (FloatDomain.lean), so no rounding of an inexact root is in question. -/
theorem sqrt?_nearest {p e : Nat} {s : Format} (hs : spec? p e = some s) {m : Nat} {q : Int}
    {hm : 0 < m} (hd : Datum s (.finite .positive m q hm)) {u : UnpackedFloat}
    (h : sqrt? s (.finite .positive m q hm) = some u) :
    ∃ r q' hr, u = .finite .positive r q' hr ∧ Datum s u ∧
      tnMag p e u = some (r * 2 ^ (q' + (shift p e : Int)).toNat) ∧
      r * 2 ^ (q' + (shift p e : Int)).toNat * (r * 2 ^ (q' + (shift p e : Int)).toNat) =
        m * 2 ^ (q + 2 * (shift p e : Int)).toNat ∧
      ∀ d w, Datum s d → tnMag p e d = some w → w * w = m * 2 ^ (q + 2 * (shift p e : Int)).toNat →
        w = r * 2 ^ (q' + (shift p e : Int)).toNat := by
  obtain ⟨hp, he, hw, hpb, hsh, hE, hmin⟩ := fnr_format hs
  have hB1 := fu_one_le_exponentBias s
  have e2 : ∀ x : Int, x.ediv 2 = x / 2 := fun _ => rfl
  -- the operand's bounds
  have hop : m < 2 ^ s.mantissaBits ∧ 1 - (s.exponentBias : Int) - s.mantissaBitsWithoutImplicit ≤ q ∧
      q ≤ (s.exponentBias : Int) - s.mantissaBitsWithoutImplicit := by
    have hpw : 2 ^ s.mantissaBits = 2 * 2 ^ s.mantissaBitsWithoutImplicit := by
      rw [fu_mantissaBits]; exact Nat.pow_succ'
    simp only [Datum] at hd
    omega
  obtain ⟨hmlt, hqlo, hqhi⟩ := hop
  -- the result of `UnpackedFloat.sqrt`, kept by the filter where it squares to the operand
  obtain ⟨r, e', hr, hS, heq, rfl⟩ := frr_sqrt?_some h
  obtain ⟨acc, hform⟩ := frr_sqrt_form s (q := q) hm
  have hτ1 : min (q.ediv 2) (s.targetExponent ((totalExponent m q + 1).ediv 2)) ≤ q.ediv 2 :=
    Int.min_le_left ..
  have hτ2 : min (q.ediv 2) (s.targetExponent ((totalExponent m q + 1).ediv 2)) ≤
      s.targetExponent ((totalExponent m q + 1).ediv 2) := Int.min_le_right ..
  generalize hτ : min (q.ediv 2) (s.targetExponent ((totalExponent m q + 1).ediv 2)) = τ at hform hτ1 hτ2
  rw [hS] at hform
  have hτe := frr_rwa_exp_le s _ _ _ _ hform.symm
  rw [e2] at hτ1
  -- `r²·2^(2e') = m·2^q`
  have hsq : r * r * 2 ^ (2 * e' - min (2 * e') q).toNat = m * 2 ^ (q - min (2 * e') q).toNat := by
    have h0 := heq
    unfold cmpScaled at h0
    have h1 := Int.compare_eq_eq.1 h0
    exact_mod_cast h1
  -- so the shifted significand is the square of `R = r·2^(e' − τ)`
  have hR : m * 2 ^ (q - 2 * τ).toNat = r * 2 ^ (e' - τ).toNat * (r * 2 ^ (e' - τ).toNat) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (q - min (2 * e') q).toNat)
    calc m * 2 ^ (q - 2 * τ).toNat * 2 ^ (q - min (2 * e') q).toNat
        = m * 2 ^ (q - min (2 * e') q).toNat * 2 ^ (q - 2 * τ).toNat := Nat.mul_right_comm ..
      _ = r * r * 2 ^ (2 * e' - min (2 * e') q).toNat * 2 ^ (q - 2 * τ).toNat := by rw [hsq]
      _ = r * r * 2 ^ ((e' - τ).toNat + (e' - τ).toNat + (q - min (2 * e') q).toNat) := by
          rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      _ = _ := by rw [Nat.pow_add, Nat.pow_add]; ac_rfl
  generalize hRd : r * 2 ^ (e' - τ).toNat = R at hR
  have hRpos : 0 < R := hRd ▸ Nat.mul_pos hr (Nat.two_pow_pos _)
  have hex := frr_sqrt_exact s hm (R := R) (by rw [hτ, Nat.shiftLeft_eq]; exact hR)
  rw [hτ, hS] at hex
  -- the root's exponent is at most its last digit's, so `round` is that `roundWithAccuracy`
  have hl := fnr_log2_mul_pow hm (q - 2 * τ).toNat
  rw [hR] at hl
  have hl2 : (R * R).log2 < 2 * (R.log2 + 1) := by
    have hlt := Nat.lt_log2_self (n := R)
    rw [Nat.log2_lt (Nat.pos_iff_ne_zero.1 (Nat.mul_pos hRpos hRpos))]
    calc R * R < 2 ^ (R.log2 + 1) * 2 ^ (R.log2 + 1) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      _ = 2 ^ (2 * (R.log2 + 1)) := by rw [← Nat.pow_add]; congr 1; omega
  have hT : ∀ x, s.targetExponent x = max (x - s.mantissaBits) s.minExponent := fun _ => rfl
  have hτT : τ ≤ s.targetExponent (totalExponent R τ) := by
    rw [hT] at hτ2 ⊢
    unfold totalExponent at hτ2 ⊢
    rw [e2] at hτ2
    omega
  have hround := frr_round_rwa s .positive R τ hτT
  -- the root is at most the largest finite datum
  have hguard : cmpScaled ((R : Int).natAbs : Int) τ ((2 ^ s.mantissaBits - 1 : Nat) : Int)
      ((s.exponentBias : Int) - s.mantissaBitsWithoutImplicit) ≠ .gt := by
    rw [Int.natAbs_natCast]
    have hl1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hRpos)
    have hlt := Nat.lt_log2_self (n := R)
    -- `2ℓ < p + (q − 2τ)` from `R·R = m·2^(q − 2τ) < 2^p·2^(q − 2τ)`
    have hc : 2 ^ (R.log2 + R.log2) < 2 ^ (s.mantissaBits + (q - 2 * τ).toNat) := by
      rw [Nat.pow_add, Nat.pow_add]
      calc 2 ^ R.log2 * 2 ^ R.log2 ≤ R * R := Nat.mul_le_mul hl1 hl1
        _ = m * 2 ^ (q - 2 * τ).toNat := hR.symm
        _ < 2 ^ s.mantissaBits * 2 ^ (q - 2 * τ).toNat :=
            (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 hmlt
    have hc' := (Nat.pow_lt_pow_iff_right (by decide)).1 hc
    have hpw : 2 ^ s.mantissaBits = 2 * 2 ^ s.mantissaBitsWithoutImplicit := by
      rw [fu_mantissaBits]; exact Nat.pow_succ'
    have hw1 : 1 ≤ 2 ^ s.mantissaBitsWithoutImplicit := Nat.one_le_two_pow
    rw [fu_mantissaBits] at hc'
    unfold cmpScaled
    dsimp only
    generalize hz : min τ ((s.exponentBias : Int) - s.mantissaBitsWithoutImplicit) = z
    have hN : R * 2 ^ (τ - z).toNat ≤ (2 ^ s.mantissaBits - 1) * 2 ^ ((s.exponentBias : Int) -
        s.mantissaBitsWithoutImplicit - z).toNat := by
      calc R * 2 ^ (τ - z).toNat ≤ 2 ^ (R.log2 + 1) * 2 ^ (τ - z).toNat :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
        _ = 2 ^ (R.log2 + 1 + (τ - z).toNat) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (s.mantissaBitsWithoutImplicit + ((s.exponentBias : Int) -
            s.mantissaBitsWithoutImplicit - z).toNat) :=
            Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ s.mantissaBitsWithoutImplicit * 2 ^ ((s.exponentBias : Int) -
            s.mantissaBitsWithoutImplicit - z).toNat := Nat.pow_add 2 _ _
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hN' := Int.ofNat_le.2 hN
    push_cast at hN'
    intro hc2
    rw [Int.compare_eq_gt] at hc2
    omega
  -- so `nearest?` at the root gives the result
  have hnear : nearest? s (R : Int) τ = some (.finite .positive r e' hr) := by
    unfold nearest?
    rw [exact_maxValue]
    simp only [ne_eq, Int.natCast_eq_zero, Nat.pos_iff_ne_zero.1 hRpos, not_false_eq_true,
      hguard, and_self, ↓reduceIte]
    rw [fnr_normalize s τ _ (by omega)]
    have hsg : tnSign (R : Int) = .positive := by unfold tnSign; simp
    rw [hsg, Int.natAbs_natCast, hround, ← hex]
  obtain ⟨m', q'', hm', hfu, hdat, -⟩ := nearest?_nearest hs hnear
  have hdat' := hdat
  simp only [Datum] at hdat'
  -- the magnitudes
  have hQS : 1 ≤ e' + (shift p e : Int) := by omega
  refine ⟨r, e', hr, rfl, hfu ▸ hdat, rfl, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (q - min (2 * e') q).toNat)
    calc r * 2 ^ (e' + (shift p e : Int)).toNat * (r * 2 ^ (e' + (shift p e : Int)).toNat) *
          2 ^ (q - min (2 * e') q).toNat
        = r * r * 2 ^ (2 * e' - min (2 * e') q).toNat * 2 ^ (q + 2 * (shift p e : Int)).toNat := by
          rw [Nat.mul_assoc (r * r), ← Nat.pow_add]
          rw [show (2 * e' - min (2 * e') q).toNat + (q + 2 * (shift p e : Int)).toNat =
            (e' + (shift p e : Int)).toNat + (e' + (shift p e : Int)).toNat +
              (q - min (2 * e') q).toNat by omega, Nat.pow_add, Nat.pow_add]
          ac_rfl
      _ = m * 2 ^ (q - min (2 * e') q).toNat * 2 ^ (q + 2 * (shift p e : Int)).toNat := by rw [hsq]
      _ = _ := Nat.mul_right_comm ..
  · intro d w _ _ hww
    apply Nat.mul_self_inj.1
    rw [hww]
    symm
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (q - min (2 * e') q).toNat)
    calc r * 2 ^ (e' + (shift p e : Int)).toNat * (r * 2 ^ (e' + (shift p e : Int)).toNat) *
          2 ^ (q - min (2 * e') q).toNat
        = r * r * 2 ^ (2 * e' - min (2 * e') q).toNat * 2 ^ (q + 2 * (shift p e : Int)).toNat := by
          rw [Nat.mul_assoc (r * r), ← Nat.pow_add]
          rw [show (2 * e' - min (2 * e') q).toNat + (q + 2 * (shift p e : Int)).toNat =
            (e' + (shift p e : Int)).toNat + (e' + (shift p e : Int)).toNat +
              (q - min (2 * e') q).toNat by omega, Nat.pow_add, Nat.pow_add]
          ac_rfl
      _ = m * 2 ^ (q - min (2 * e') q).toNat * 2 ^ (q + 2 * (shift p e : Int)).toNat := by rw [hsq]
      _ = _ := Nat.mul_right_comm ..

end KCore.KFloat
