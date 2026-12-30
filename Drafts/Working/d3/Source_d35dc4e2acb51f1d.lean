import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by

  have hu' : (1024 : ℝ) ≤ U := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ U := by linarith only [hu']
  have hroot : ∀ a b : ℝ, 0 ≤ b → a ^ 3 ≤ b ^ 3 → a ≤ b := by
    intro a b hb h
    by_contra! hlt
    exact (not_lt_of_ge h) (pow_lt_pow_left₀ hlt hb (by decide : (3 : ℕ) ≠ 0))
  have hx' : (U : ℝ)^401 ≤ x := by
    apply hroot _ _ hx
    rw [← pow_mul, show (401 : ℕ) * 3 = 1203 by decide]
    exact hpow
  have h400 : (U : ℝ) ≤ (U : ℝ)^400 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ (400 : ℕ))
  rw [show 401 = 400 + 1 from rfl, pow_succ] at hx'
  have hbig := mul_le_mul_of_nonneg_left hu' (show 0 ≤ (U : ℝ)^400 by positivity)
  have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have aux : ∀ u y l : ℝ, 1 ≤ u → u ≤ y → 1024 * y ≤ u * y → y * u ≤ x → l ≤ 1 → l * (2*u+1) + -x/2 ≤ -u + l * -y := by
    intro u y l hu1 huy hlarge hyx hl
    have hl1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*u+1 by linarith only [hu1])
    have hl2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ y by linarith only [hu1, huy])
    linarith only [hu1, huy, hlarge, hyx, hl1, hl2]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  exact aux _ _ _ h1 h400 (by simpa only [mul_comm] using hbig) hx' hlog
end Q484.Scales
