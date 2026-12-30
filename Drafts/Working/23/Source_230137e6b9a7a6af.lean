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
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have hcr : 0 ≤ (r : ℝ) * Real.log c := mul_nonneg (by positivity) (Real.log_nonneg hc1)
  constructor
  · intro e
    rw [weight, Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_of_nonneg (show 0 ≤ (c : ℝ) ^ (r - ∑ i ∈ e.support, e i) by positivity), mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ hc1 (Nat.sub_le _ _)) (hcoeff e) (abs_nonneg _) (by positivity)
  · rw [← Real.mul_rpow (by positivity) (by linarith : 0 ≤ Real.log H), Real.log_mul (by positivity) (by linarith), Real.log_pow]
    apply Real.rpow_le_rpow (by linarith) _ hD.le
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    have hm := (le_div_iff₀ h2).mpr (mul_le_mul_of_nonneg_left hlog hcr)
    linarith
end Q484.Quant
