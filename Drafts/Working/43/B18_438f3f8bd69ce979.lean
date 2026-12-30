import Mathlib
namespace Q484.Scales

theorem bench17_B18 (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by
  have huR : (1024 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu
  have hu1 : (1 : ℝ) ≤ (U : ℝ) := by linarith
  have hu0 : (0 : ℝ) ≤ (U : ℝ) := by linarith
  have hx1 : (U : ℝ) ^ 401 ≤ x := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hx
    rw [← pow_mul]
    exact hpow
  have hx2 : 10 * (U : ℝ) ^ 400 ≤ x := by
    rw [pow_succ] at hx1
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (show (10 : ℝ) ≤ (U : ℝ) by linarith) (pow_nonneg hu0 400)).trans hx1
  have hbig : (U : ℝ) ≤ (U : ℝ) ^ 400 := by
    calc
      (U : ℝ) = (U : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hu1 (by decide)
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hA := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * (U : ℝ) + 1 by linarith)
  have hB := mul_le_mul_of_nonneg_left hlog (pow_nonneg hu0 400)
  rw [← Real.rpow_natCast (2 : ℝ) (2 * U + 1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [hA, hB, hx2, hbig, hu1]
end Q484.Scales
