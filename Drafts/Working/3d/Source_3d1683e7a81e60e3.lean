import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by

  have hu' : (1024 : ℝ) ≤ U := by exact_mod_cast hu
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hp : (U : ℝ) ≤ (U : ℝ)^400 := by
    simpa using (pow_le_pow_right₀ hu1 (show 1 ≤ 400 by decide))
  have hx' : (U : ℝ)^401 ≤ x := by
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn hx (show (3 : ℕ) ≠ 0 by decide)
    rw [← pow_mul] at hh
    exact (not_lt_of_ge hpow) hh
  rw [show 401 = 400 + 1 by decide, pow_succ] at hx'
  have hbig := mul_le_mul_of_nonneg_left hu' (show 0 ≤ (U : ℝ)^400 by positivity)
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [← Real.rpow_natCast (2 : ℝ) (2*U+1), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * (U : ℝ) + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ (U : ℝ)^400 by positivity)
  linarith

end Q484.Scales
