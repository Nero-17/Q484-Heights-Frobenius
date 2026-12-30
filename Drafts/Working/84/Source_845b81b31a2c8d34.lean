import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by
  have hu' : (1024 : ℝ) ≤ U := by exact_mod_cast hu
  have hxu : (U:ℝ)^401 ≤ x := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h hx (by decide : (3:ℕ) ≠ 0)
    rw [← pow_mul] at ht
    exact (not_lt_of_ge hpow) ht
  have hu₁ : (1 : ℝ) ≤ U := by linarith
  have hu₂ : (U:ℝ) ≤ (U:ℝ)^400 := by
    simpa using pow_le_pow_right₀ hu₁ (by decide : 1 ≤ (400:ℕ))
  have hlarge : 1024 * (U:ℝ)^400 ≤ x := by
    calc
      _ ≤ (U:ℝ) * (U:ℝ)^400 := mul_le_mul_of_nonneg_right hu' (by positivity)
      _ = (U:ℝ)^401 := by rw [pow_succ' (U:ℝ) 400]
      _ ≤ x := hxu
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← Real.rpow_natCast (2:ℝ) (2*U+1), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2 * U + 1)
  have h₂ := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ (U:ℝ)^400)
  linarith
end Q484.Scales
