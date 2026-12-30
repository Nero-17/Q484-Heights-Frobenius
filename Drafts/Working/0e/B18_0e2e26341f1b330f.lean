import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by
  have hU : (1024 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ (U : ℝ) := by linarith only [hU]
  have cube (y : ℝ) (hy : y ^ 3 ≤ x ^ 3) : y ≤ x := by
    apply le_of_not_gt
    intro h
    exact hy.not_gt (pow_lt_pow_left₀ h hx (by decide : (3 : ℕ) ≠ 0))
  have hlarge : (U : ℝ) ^ 401 ≤ x := by
    apply cube
    rw [← pow_mul]
    exact hpow
  have hstep : (U : ℝ) ^ 400 * (U : ℝ) ≤ x := by
    rw [← pow_succ]
    exact hlarge
  have hsmall : (U : ℝ) ≤ (U : ℝ) ^ 400 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show (1 : ℕ) ≤ 400 by decide)
  have hbound := mul_le_mul_of_nonneg_left hU (show 0 ≤ (U : ℝ) ^ 400 from
    (show (0 : ℝ) ≤ (U : ℝ) by positivity).trans hsmall)
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [h]
  rw [← Real.rpow_natCast (2 : ℝ) (2*U+1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have ha := mul_le_mul_of_nonneg_right hlog (show (0 : ℝ) ≤ 2 * (U : ℝ) + 1 by positivity)
  have hb := mul_le_mul_of_nonneg_right hlog (show (0 : ℝ) ≤ (U : ℝ) ^ 400 by positivity)
  linarith only [ha, hb, hbound, hstep, hsmall, h1]
end Q484.Scales
