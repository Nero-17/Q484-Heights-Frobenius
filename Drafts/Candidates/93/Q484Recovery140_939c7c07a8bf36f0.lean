import N17HPInnerExpWitness
import JMapHeightN17Torsion

namespace Q484.Native1421
open PowerSeries Finset
noncomputable section
variable {K : Type} [Field K] [CharZero K]

/-- The twice integrated regular part of -X, for U = q² X.
The constant and linear coefficients are fixed by the sigma normalization. -/
def hp140LogSigma (U : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => if n < 2 then 0 else
    -coeff n U / ((n : K) * ((n : K) - 1))

theorem hp140LogSigma_coeff (U : PowerSeries K) (n : ℕ) :
    coeff (n+2) (hp140LogSigma U) * (((n+2 : ℕ) : K) * (((n+2 : ℕ) : K) - 1)) =
      -coeff (n+2) U := by
  rw [hp140LogSigma, coeff_mk, if_neg (by omega)]
  apply div_mul_cancel₀
  push_cast
  rw [show (n : K) + 2 - 1 = (n : K) + 1 by ring]
  exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (n+1))
    (by exact_mod_cast Nat.succ_ne_zero n)

def hp140Scalar (U : PowerSeries K) : PowerSeries K :=
  (-(C (2 : K) * U)) * (X * PowerSeries.derivative U - C (2 : K) * U)⁻¹ *
    (n17Exp (hp140LogSigma U))⁻¹

theorem hp140Scalar_one (U : PowerSeries K) (hU : constantCoeff U = 1) :
    constantCoeff (hp140Scalar U) = 1 := by
  have hz : constantCoeff (hp140LogSigma U) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hp140LogSigma, coeff_mk]
    simp
  have hσ : constantCoeff (n17Exp (hp140LogSigma U)) = 1 := by
    unfold n17Exp
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hz,
      constantCoeff_exp, map_one]
  unfold hp140Scalar
  rw [map_mul, map_mul, map_neg, map_mul, constantCoeff_C, hU,
    PowerSeries.constantCoeff_inv, map_sub, map_mul, constantCoeff_X,
    map_mul, constantCoeff_C, hU, PowerSeries.constantCoeff_inv, hσ]
  simp only [mul_one, zero_mul, zero_sub, inv_one]
  exact mul_inv_cancel₀ (by norm_num)

theorem recovery140_hp_actual (g₂ : K) (x : Fin 3 → K) (U : PowerSeries K)
    (hU : constantCoeff U = 1) :
    let S := hp140Scalar U
    let E := n17Exp (n17Inner g₂ x)
    constantCoeff S = 1 ∧ constantCoeff E = 1 ∧
    n17Rec (n17Inner g₂ x) E ∧ IsUnit (S * E) ∧
    S * E * (S * E)⁻¹ = 1 ∧ constantCoeff ((S * E)⁻¹) = 1 ∧
    ∀ n : ℕ, coeff (n+1) ((S * E)⁻¹) =
      -(∑ z ∈ antidiagonal (n+1),
        if z.2 < n+1 then coeff z.1 (S * E) * coeff z.2 ((S * E)⁻¹) else 0) := by
  have hs := hp140Scalar_one U hU
  obtain ⟨E, he, hc, hr, _, _, _, rest⟩ :=
    n17HPInnerExpWitness g₂ x (hp140Scalar U) hs
  subst E
  exact ⟨hs, hc, hr, rest⟩

theorem recovery140_hp_cancel (g₂ : K) (x : Fin 3 → K) (U Y : PowerSeries K)
    (hU : constantCoeff U = 1) :
    let H := hp140Scalar U * n17Exp (n17Inner g₂ x)
    Y * H * H⁻¹ = Y := by
  obtain ⟨hs, he, _⟩ := recovery140_hp_actual g₂ x U hU
  exact Q484.HeightDisk.recovery140_cancel _ _ Y hs he

end
end Q484.Native1421
