import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by

  have hU : (1024 : ℝ) ≤ U := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ U := by linarith only [hU]
  have hlarge : (U : ℝ) ^ 401 ≤ x := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hx (by decide : (3 : ℕ) ≠ 0)
    rw [← pow_mul] at hh
    exact (not_lt_of_ge hpow) hh
  have h400 : (U : ℝ) ≤ (U : ℝ)^400 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h1 (show (1 : ℕ) ≤ 400 by decide))
  have hx' : 1024 * (U : ℝ)^400 ≤ x := by
    rw [show (401 : ℕ) = 400 + 1 by decide, pow_succ] at hlarge
    exact le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hU (pow_nonneg (Nat.cast_nonneg U) _)) hlarge
  have finish (u v y : ℝ) (hu' : 1 ≤ u) (hv : u ≤ v) (hy : 1024 * v ≤ y) :
      Real.log 2 * (2 * u + 1) + -y / 2 ≤ -u + Real.log 2 * -v := by
    have hl : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have ha := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * u + 1 by linarith only [hu'])
    have hb := mul_le_mul_of_nonneg_right hl (show 0 ≤ v by linarith only [hu', hv])
    linarith only [ha, hb, hu', hv, hy]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  exact finish _ _ _ h1 h400 hx'
end Q484.Scales
