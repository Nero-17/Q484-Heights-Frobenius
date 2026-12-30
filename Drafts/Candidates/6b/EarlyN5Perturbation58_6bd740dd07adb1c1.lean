import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5Perturbation58 (m w b : ℕ) (hm : 2 ≤ m)
    (hw : (w : ℝ) * Real.sqrt b ≤ m) (P R T : ℝ)
    (hs : P * R ^ T ≤ (m : ℝ) ^ 3) :
    (w : ℝ) * Real.sqrt b * m * (2 : ℝ) ^ (-(2 * (m : ℝ) ^ 3)) ≤
      (2 : ℝ) ^ (-(P * R ^ T)) := by
  have htwo : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show m < 2 ^ m from Nat.lt_two_pow_self).le
  have hcube : (m : ℝ) + m ≤ (m : ℝ) ^ 3 := by
    have hsquare : (2 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsquare (Nat.cast_nonneg (α := ℝ) m)]
  calc
    _ ≤ ((2 : ℝ) ^ (m : ℝ) * 2 ^ (m : ℝ)) * 2 ^ (-(2 * (m : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hw.trans hpow) hpow (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Q484.Unnumbered20
