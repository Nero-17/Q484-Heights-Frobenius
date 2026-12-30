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
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hH' : 0 < H := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have hc0 : 0 < (c : ℝ) := by linarith
  have hlog := Real.log_nonneg hc'
  constructor
  · intro e
    rw [weight, Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_of_nonneg (pow_nonneg hc0.le _), mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ hc' (Nat.sub_le _ _)) (hcoeff e) (abs_nonneg _) (by positivity)
  · rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + (r : ℝ) * Real.log c / Real.log 2) (by linarith : 0 ≤ Real.log H)]
    rw [Real.log_mul (by positivity) hH'.ne', Real.log_pow]
    apply Real.rpow_le_rpow (by linarith [show 0 ≤ (r : ℝ) * Real.log c by positivity]) _ hD.le
    have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ (r : ℝ) * Real.log c / Real.log 2 by positivity)
    rw [div_mul_cancel₀ _ h2.ne'] at hm
    linarith
end Q484.Quant
