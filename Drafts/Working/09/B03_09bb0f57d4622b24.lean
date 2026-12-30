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
  have hc0 : (0 : ℝ) < c := by linarith
  have hH0 : 0 < H := by linarith
  constructor
  · intro e
    rw [weight]
    push_cast
    rw [abs_mul, abs_of_nonneg (pow_nonneg hc0.le _), mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ hc1 (Nat.sub_le _ _)) (hcoeff e) (abs_nonneg _) (by positivity)
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
    have hcL := Real.log_nonneg hc1
    have hmul : 0 ≤ (r:ℝ) * Real.log c / Real.log 2 := by positivity
    rw [← Real.mul_rpow (by positivity) (by linarith : 0 ≤ Real.log H)]
    apply Real.rpow_le_rpow (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (by linarith))) _ hD.le
    rw [Real.log_mul (by positivity) hH0.ne', Real.log_pow, add_mul, one_mul]
    have hh := mul_le_mul_of_nonneg_left hlog hmul
    rw [div_mul_cancel₀ _ h2.ne'] at hh
    linarith

end Q484.Quant
