import N17HPInnerExpWitness
import JMapHeightN17Torsion

namespace Q484.Native1421
open PowerSeries Finset
noncomputable section
variable {K : Type} [Field K] [CharZero K]

/-- Formal double primitive for degrees ≥ 2. Identification with log (σ/q)
requires the normalized U = q² X with U(0) = 1, linear term zero and the
actual sigma differential identity.
The constant and linear coefficients are fixed by the sigma normalization. -/
def hp140UnitLogSigma (U : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => if n < 2 then 0 else
    -coeff n U / ((n : K) * ((n : K) - 1))

theorem hp140UnitLogSigma_coeff (U : PowerSeries K) (n : ℕ) :
    coeff (n+2) (hp140UnitLogSigma U) * (((n+2 : ℕ) : K) * (((n+2 : ℕ) : K) - 1)) =
      -coeff (n+2) U := by
  rw [hp140UnitLogSigma, coeff_mk, if_neg (by omega)]
  apply div_mul_cancel₀
  push_cast
  rw [show (n : K) + 2 - 1 = (n : K) + 1 by ring]
  exact mul_ne_zero (by exact_mod_cast (show n + 2 ≠ 0 by omega))
    (by exact_mod_cast Nat.succ_ne_zero n)

def hp140UnitScalar (U : PowerSeries K) : PowerSeries K :=
  (-(C (2 : K) * U)) * (X * PowerSeries.derivative U - C (2 : K) * U)⁻¹ *
    (n17Exp (hp140UnitLogSigma U))⁻¹

theorem hp140UnitScalar_one (U : PowerSeries K) (hU : constantCoeff U ≠ 0) :
    constantCoeff (hp140UnitScalar U) = 1 := by
  have hz : constantCoeff (hp140UnitLogSigma U) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hp140UnitLogSigma, coeff_mk]
    simp
  have hσ : constantCoeff (n17Exp (hp140UnitLogSigma U)) = 1 := by
    unfold n17Exp
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hz,
      constantCoeff_exp, map_one]
  unfold hp140UnitScalar
  rw [map_mul, map_mul, map_neg, map_mul, constantCoeff_C,
    PowerSeries.constantCoeff_inv, map_sub, map_mul, constantCoeff_X,
    map_mul, constantCoeff_C, PowerSeries.constantCoeff_inv, hσ]
  simp only [mul_one, zero_mul, zero_sub, inv_one]
  exact mul_inv_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hU))

theorem recovery140_unit_hp_actual (g₂ : K) (x : Fin 3 → K) (U : PowerSeries K)
    (hU : constantCoeff U ≠ 0) :
    let S := hp140UnitScalar U
    let E := n17Exp (n17Inner g₂ x)
    constantCoeff S = 1 ∧ constantCoeff E = 1 ∧
    n17Rec (n17Inner g₂ x) E ∧ IsUnit (S * E) ∧
    S * E * (S * E)⁻¹ = 1 ∧ constantCoeff ((S * E)⁻¹) = 1 ∧
    ∀ n : ℕ, coeff (n+1) ((S * E)⁻¹) =
      -(∑ z ∈ antidiagonal (n+1),
        if z.2 < n+1 then coeff z.1 (S * E) * coeff z.2 ((S * E)⁻¹) else 0) := by
  have hs := hp140UnitScalar_one U hU
  obtain ⟨E, he, hc, hr, _, _, _, rest⟩ :=
    n17HPInnerExpWitness g₂ x (hp140UnitScalar U) hs
  subst E
  exact ⟨hs, hc, hr, rest⟩

theorem recovery140_unit_hp_cancel (g₂ : K) (x : Fin 3 → K) (U Y : PowerSeries K)
    (hU : constantCoeff U ≠ 0) :
    let H := hp140UnitScalar U * n17Exp (n17Inner g₂ x)
    Y * H * H⁻¹ = Y := by
  obtain ⟨hs, he, _⟩ := recovery140_unit_hp_actual g₂ x U hU
  exact Q484.HeightDisk.recovery140_cancel _ _ Y hs he

end
end Q484.Native1421
