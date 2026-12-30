import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by

  have bound (u y : ℝ) (n : ℕ) (hn : 1 ≤ n) (hu' : 1024 ≤ u) (hy : 0 ≤ y)
      (hp : u ^ ((n + 1) * 3) ≤ y ^ 3) : u ≤ u ^ n ∧ 1024 * u ^ n ≤ y := by
    have h1 : 1 ≤ u := by linarith only [hu']
    have hu0 : 0 ≤ u := by linarith only [h1]
    have hn' : u ≤ u ^ n := by simpa only [pow_one] using pow_le_pow_right₀ h1 hn
    rw [pow_mul, pow_succ u n] at hp
    have hm : u ^ n * u ≤ y := by
      by_contra! bad
      exact (not_lt_of_ge hp) (pow_lt_pow_left₀ bad hy (by decide : (3 : ℕ) ≠ 0))
    exact ⟨hn', (mul_comm (1024:ℝ) (u^n)).le.trans ((mul_le_mul_of_nonneg_left hu' (pow_nonneg hu0 n)).trans hm)⟩
  have finish (u v y : ℝ) (hu' : 1 ≤ u) (hv : u ≤ v) (hy : 1024 * v ≤ y) :
      Real.log 2 * (2 * u + 1) + -y / 2 ≤ -u + Real.log 2 * -v := by
    have hl : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have ha := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * u + 1 by linarith only [hu'])
    have hb := mul_le_mul_of_nonneg_right hl (show 0 ≤ v by linarith only [hu', hv])
    linarith only [ha, hb, hu', hv, hy]
  have hU : (1024 : ℝ) ≤ U := by exact_mod_cast hu
  obtain ⟨hv, hy⟩ := bound U x 400 (by decide) hU hx hpow
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  exact finish _ _ _ (by linarith only [hU]) hv hy
end Q484.Scales
