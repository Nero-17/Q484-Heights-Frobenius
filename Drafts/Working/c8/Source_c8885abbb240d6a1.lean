import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by
  have aux : ∀ k : ℕ, 1 ≤ k → (U:ℝ)^((k+1)*3) ≤ x^3 → (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤ Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^k)) := by
    intro k hk hp
    have hu₀ : (1024 : ℝ) ≤ U := by exact_mod_cast hu
    have hu₁ : (1 : ℝ) ≤ U := by linarith
    have hu₂ : (U:ℝ) ≤ (U:ℝ)^k := by
      simpa only [pow_one] using pow_le_pow_right₀ hu₁ hk
    rw [pow_mul] at hp
    have hxu := le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hx hp
    have hlarge : 1024 * (U:ℝ)^k ≤ x := by
      rw [pow_succ'] at hxu
      exact (mul_le_mul_of_nonneg_right hu₀ (by positivity : (0:ℝ) ≤ (U:ℝ)^k)).trans hxu
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [← Real.rpow_natCast (2:ℝ) (2*U+1), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2 * U + 1)
    have h₂ := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ (U:ℝ)^k)
    linarith
  exact aux 400 (by decide) hpow
end Q484.Scales
