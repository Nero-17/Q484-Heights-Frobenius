import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by
  have hU : (1024 : ℝ) ≤ U := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ U := by linarith
  have h2 : (U : ℝ) ≤ (U : ℝ)^400 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 400 by decide)
  have h3 : (U : ℝ)^401 ≤ x := by
    apply (pow_le_pow_iff_left₀ (by positivity) hx (show (3 : ℕ) ≠ 0 by decide)).mp
    rw [← pow_mul]
    exact hpow
  rw [show (401 : ℕ) = 400 + 1 from rfl, pow_succ] at h3
  have h4 := mul_le_mul_of_nonneg_left hU (show 0 ≤ (U : ℝ)^400 by positivity)
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [← Real.rpow_natCast (2 : ℝ) (2*U+1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have h5 := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * (U : ℝ) + 1 + (U : ℝ)^400 by positivity)
  linarith
end Q484.Scales
