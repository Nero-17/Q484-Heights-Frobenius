import Q484Recovery140Unit

namespace Q484.Native1421
open PowerSeries
noncomputable section
variable {K : Type} [Field K] [CharZero K]

theorem hp140Sigma_double (U : PowerSeries K) (n : ℕ) :
    coeff n (PowerSeries.derivative (PowerSeries.derivative (hp140UnitLogSigma U))) =
      -coeff (n+2) U := by
  rw [coeff_derivative, coeff_derivative]
  have h := hp140UnitLogSigma_coeff U n
  push_cast at h ⊢
  convert h using 1 <;> ring

theorem hp140Sigma_equation (U : PowerSeries K)
    (h₀ : coeff 0 U = 1) (h₁ : coeff 1 U = 0) :
    X ^ 2 * PowerSeries.derivative (PowerSeries.derivative (hp140UnitLogSigma U)) =
      1 - U := by
  ext n
  match n with
  | 0 => simp only [coeff_X_pow_mul', map_sub, coeff_one, h₀]; norm_num
  | 1 => simp only [coeff_X_pow_mul', map_sub, coeff_one, h₁]; norm_num
  | n+2 =>
    rw [coeff_X_pow_mul, hp140Sigma_double, map_sub, coeff_one,
      if_neg (by omega), zero_sub]

theorem hp140Sigma_unique (U L : PowerSeries K)
    (h₀ : coeff 0 L = 0) (h₁ : coeff 1 L = 0)
    (h : X ^ 2 * PowerSeries.derivative (PowerSeries.derivative L) = 1 - U) :
    L = hp140UnitLogSigma U ∧ n17Exp L = n17Exp (hp140UnitLogSigma U) := by
  suffices he : L = hp140UnitLogSigma U from ⟨he, congrArg n17Exp he⟩
  apply PowerSeries.derivative.ext
  · apply PowerSeries.derivative.ext
    · ext n
      rw [hp140Sigma_double, ← coeff_X_pow_mul _ 2 n, h, map_sub, coeff_one,
        if_neg (by omega), zero_sub]
    · rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
        coeff_derivative, coeff_derivative, hp140UnitLogSigma, coeff_mk]
      simp [h₁]
  · rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      hp140UnitLogSigma, coeff_mk]
    simp [h₀]

end
end Q484.Native1421
