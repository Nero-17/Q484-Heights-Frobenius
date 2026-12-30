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
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  have hH0 : 0 < H := by linarith
  constructor
  · intro e
    rw [weight]
    push_cast
    rw [abs_mul, abs_pow, abs_of_pos hc0, mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ hc1 (Nat.sub_le _ _)) (hcoeff e) (abs_nonneg _) (by positivity)
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hH
    have hh : 0 < Real.log H := h2.trans_le hl
    have hc' := Real.log_nonneg hc1
    rw [Real.log_mul (by positivity) hH0.ne', Real.log_pow, ← Real.mul_rpow (by positivity) hh.le]
    apply Real.rpow_le_rpow (by positivity) _ hD.le
    rw [add_mul, one_mul, add_comm (Real.log H)]
    have aux : (r:ℝ) * Real.log c ≤ r * Real.log c / Real.log 2 * Real.log H := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ h2).2 (mul_le_mul_of_nonneg_left hl (by positivity))
    linarith
end Q484.Quant
