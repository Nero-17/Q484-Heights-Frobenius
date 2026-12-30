import H144145Bridge
import Q484.HeightDisk.LongUnits

namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk
noncomputable section
variable {K : Type} [NormedField K] [CharZero K]

theorem hp140UnitLogSigma_eq_sigmaLog (U : PowerSeries K) :
    hp140UnitLogSigma U = sigmaLog U := by
  ext n
  rw [hp140UnitLogSigma, sigmaLog, coeff_mk, coeff_mk]
  by_cases hn : n < 2
  · rw [if_pos hn, if_pos hn]
  · rw [if_neg hn, if_neg hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

theorem hp144Sigma_eq_sigmaSeries (U : PowerSeries K) :
    hp144Sigma U = sigmaSeries U := by
  unfold hp144Sigma sigmaSeries
  rw [hp140UnitLogSigma_eq_sigmaLog]
  rfl

variable [IsUltrametricDist K]

theorem hp144Sigma_cube (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (U : PowerSeries K) (hU : ∀ n, ‖coeff n U‖ ≤ (p : ℝ)^n) :
    UnitBound ((p : ℝ)^3) (hp144Sigma U) := by
  rw [hp144Sigma_eq_sigmaSeries]
  exact sigmaExp_cube p (sigmaLog U) (sigmaLog_constantCoeff U) (sigmaLog_bound p U hU)

theorem hp144Sigma_longX (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p : ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1) :
    UnitBound ((p : ℝ)^3) (hp144Sigma (longX A T b₂)) := by
  exact hp144Sigma_cube p _ (longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂).1.2

end
end Q484.Native1421
