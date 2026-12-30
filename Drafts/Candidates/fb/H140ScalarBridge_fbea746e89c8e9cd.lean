import H140SigmaExp
import Q484.HeightDisk.LongUnits
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]

theorem hp144Param_eq_sSeries (U : PowerSeries K) (hU : constantCoeff U = 1) :
    hp144Param U = sSeries U := by
  have htwo : (2 : K) ≠ 0 := by norm_num
  have hC : C (2 : K) * C ((2 : K)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ htwo, map_one]
  have hd : X * derivative U - C (2 : K) * U = -C (2 : K) * ySeries U := by
    unfold ySeries
    calc
      _ = X * derivative U * (C (2 : K) * C ((2 : K)⁻¹)) - C (2 : K) * U := by
        rw [hC, mul_one]
      _ = _ := by ring
  have hy : constantCoeff (ySeries U) = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact ySeries_zero U (by rw [coeff_zero_eq_constantCoeff]; exact hU)
  have hn : constantCoeff (-C (2 : K) * ySeries U) ≠ 0 := by
    rw [map_mul, map_neg, constantCoeff_C, hy, mul_one]
    exact neg_ne_zero.mpr htwo
  have hne : -C (2 : K) * ySeries U ≠ 0 := by
    intro h
    exact hn (by rw [h, map_zero])
  unfold hp144Param sSeries
  rw [hd]
  apply mul_right_cancel₀ hne
  calc
    _ = -(C (2 : K) * U) * ((-C (2 : K) * ySeries U) *
        (-C (2 : K) * ySeries U)⁻¹) := by ring
    _ = -(C (2 : K) * U) := by rw [PowerSeries.mul_inv_cancel _ hn, mul_one]
    _ = -(C (2 : K) * U) * (ySeries U * (ySeries U)⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ (hy.trans_ne one_ne_zero), mul_one]
    _ = _ := by ring

theorem hp140UnitScalar_eq_scalarSeries (U : PowerSeries K) (hU : constantCoeff U = 1) :
    hp140UnitScalar U = scalarSeries U := by
  change hp144Param U * (hp144Sigma U)⁻¹ = _
  rw [hp144Param_eq_sSeries U hU, hp144Sigma_eq_sigmaSeries]
  rfl

theorem hp140LongBounds (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1) :
    let F := longX A T b₂
    constantCoeff F = 1 ∧ coeff 1 F = 0 ∧
    hp140UnitScalar F = scalarSeries F ∧
    UnitBound ((p:ℝ)^2) (hp144Param F) ∧
    UnitBound ((p:ℝ)^3) (hp144Param F) ∧
    UnitBound ((p:ℝ)^3) (hp144Sigma F) ∧
    UnitBound ((p:ℝ)^3) (hp140UnitScalar F) := by
  intro F
  obtain ⟨hx, h1, _, hs, _, he, hw⟩ := longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have eq := hp140UnitScalar_eq_scalarSeries F hx.1
  refine ⟨hx.1, h1, eq, ?_⟩
  rw [hp144Param_eq_sSeries F hx.1, hp144Sigma_eq_sigmaSeries, eq]
  exact ⟨hs, hs.mono (one_le_pow₀ hp) (pow_le_pow_right₀ hp (by decide : 2 ≤ 3)), he, hw⟩
end
end Q484.Native1421
