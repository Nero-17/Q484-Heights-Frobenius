import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by

  have huR : (1024 : ℝ) ≤ U := by exact_mod_cast hu
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have cubeBound (y : ℝ) (hy : y ^ 3 ≤ x ^ 3) : y ≤ x := by
    by_contra! h
    exact (not_lt_of_ge hy) (pow_lt_pow_left₀ h hx (by decide : (3 : ℕ) ≠ 0))
  have main (n : ℕ) (hn : 1 ≤ n) (hp : (U : ℝ) ^ ((n + 1) * 3) ≤ x ^ 3) :
      (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤ Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^n)) := by
    rw [pow_mul] at hp
    have hlarge := cubeBound _ hp
    rw [pow_succ] at hlarge
    have hdom : (U : ℝ) ≤ (U : ℝ) ^ n := by
      simpa only [pow_one] using (pow_le_pow_right₀ hu1 hn)
    have hscale := mul_le_mul_of_nonneg_left huR (show 0 ≤ (U : ℝ)^n by positivity)
    have hl : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    rw [← Real.rpow_natCast (2 : ℝ) (2*U+1), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * (U : ℝ) + 1 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ (U : ℝ)^n by positivity)
    linarith
  exact main 400 (by decide) hpow

end Q484.Scales
