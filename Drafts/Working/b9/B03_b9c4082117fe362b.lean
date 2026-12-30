import Mathlib
namespace Q484.Quant
open MvPolynomial

theorem bench15_B03 {ι : Type*} (f g : MvPolynomial ι ℤ)
    {c r : ℕ} (hc : 0 < c) {H D : ℝ} (hH : 2 ≤ H) (hD : 0 < D)
    (hcoeff : ∀ e, |(f.coeff e : ℝ)| ≤ H)
    (weight : ∀ e, g.coeff e = f.coeff e * (c : ℤ) ^ (r - ∑ i ∈ e.support, e i)) :
    (∀ e, |(g.coeff e : ℝ)| ≤ (c:ℝ)^r * H) ∧
    Real.log ((c:ℝ)^r * H) ^ D ≤
      (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcp : (0 : ℝ) < c := by linarith
  have hHp : 0 < H := by linarith
  have hlc := Real.log_nonneg hc1
  have hlH := Real.log_nonneg (show 1 ≤ H by linarith)
  have hl2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  constructor
  · intro e
    rw [weight, Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul,
      abs_of_nonneg (pow_nonneg hcp.le _), mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ hc1 (Nat.sub_le _ _)) (hcoeff e)
      (abs_nonneg _) (pow_nonneg hcp.le _)
  · have hq : 0 ≤ (r : ℝ) * Real.log c / Real.log 2 := by positivity
    rw [← Real.mul_rpow (by linarith : 0 ≤ 1 + (r : ℝ) * Real.log c / Real.log 2) hlH,
      Real.log_mul (pow_pos hcp r).ne' hHp.ne', Real.log_pow]
    apply Real.rpow_le_rpow (by positivity) _ hD.le
    rw [add_mul, one_mul, div_mul_eq_mul_div, add_comm (Real.log H)]
    refine add_le_add ?_ le_rfl
    apply (le_div_iff₀ hl2).mpr
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hH) (by positivity)

end Q484.Quant
