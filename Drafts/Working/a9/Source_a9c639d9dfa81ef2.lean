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
  have hcp : (0:ℝ) < c := by linarith
  have hp : 0 < H := by linarith
  constructor
  · intro e
    rw [weight]
    push_cast
    rw [abs_mul, abs_pow, abs_of_pos hcp, mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ hc1 (Nat.sub_le _ _)) (hcoeff e) (abs_nonneg _) (by positivity)
  · have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hH
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn := Real.log_nonneg hc1
    rw [← Real.mul_rpow (by positivity) (by linarith : 0 ≤ Real.log H)]
    apply Real.rpow_le_rpow _ _ hD.le
    · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (by linarith))
    · rw [Real.log_mul (by positivity) hp.ne', Real.log_pow, add_mul, one_mul, add_comm]
      exact add_le_add_right (by simpa [ne_of_gt h2] using mul_le_mul_of_nonneg_left hl (show 0 ≤ (r:ℝ) * Real.log c / Real.log 2 by positivity)) _
end Q484.Quant
