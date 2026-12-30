import GeoN28EndpointField
import Q484.CrystalFull.LegendreShiftActual

namespace Q484.Katz
open Q484.Crystal

set_option maxHeartbeats 1200000 in
theorem geoN28LongBase {L K : Type} [Field L] [CharZero L] [Field K] [CharZero K] [Algebra L K]
    (a : Lˣ) (t₀ t e : L) (U B : Matrix (Fin 2) (Fin 2) K) (hB : IsUnit B.det)
    (endpoint : let ρ := algebraMap L K a.val
                U = legendreShiftR (algebraMap L K t) *
                  (!![ρ,0;0,-ρ⁻¹] * B⁻¹ * !![ρ⁻¹,0;0,-ρ]) *
                  legendreShiftRInv (algebraMap L K t₀) * !![1,0;algebraMap L K e,1]) :
    ∀ i j, B i j ∈ IntermediateField.adjoin L
      (Set.range (fun ij : Fin 2 × Fin 2 => U ij.1 ij.2)) := by
  let ρ := algebraMap L K a.val
  let D : Matrix (Fin 2) (Fin 2) K := !![ρ,0;0,-ρ⁻¹]
  let E : Matrix (Fin 2) (Fin 2) K := !![ρ⁻¹,0;0,-ρ]
  let R := fun z : L => legendreShiftR (algebraMap L K z) * D
  have nz : ρ ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have field (z : L) (i j : Fin 2) : R z i j ∈ Set.range (algebraMap L K) := by
    refine ⟨(legendreShiftR z * !![a.val,0;0,-a.val⁻¹]) i j, ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [R, D, ρ, legendreShiftR, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_inv₀]
  have unit : IsUnit (R t).det := by
    have det : (R t).det = -1 := by
      unfold R
      rw [Matrix.det_mul]
      simp [D, legendreShiftR, Matrix.det_fin_two, nz]
    rw [det]
    exact isUnit_one.neg
  have cancel : E * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, nz]
  have shear : (!![1,0;algebraMap L K e,1] : Matrix (Fin 2) (Fin 2) K) *
      !![1,0;-algebraMap L K e,1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  refine geoN28EndpointField (k := L) U B (R t₀) (R t) (algebraMap L K e)
    hB (field t₀) (field t) ⟨e, rfl⟩ ?_
  have formula : U = R t * B⁻¹ * E * legendreShiftRInv (algebraMap L K t₀) *
      !![1,0;algebraMap L K e,1] := by
    dsimp only at endpoint
    simpa only [R, D, E, ρ, Matrix.mul_assoc] using endpoint
  rw [formula, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ unit, one_mul,
    Matrix.mul_assoc _ (!![1,0;algebraMap L K e,1] : Matrix (Fin 2) (Fin 2) K), shear, mul_one]
  change _ * (legendreShiftR (algebraMap L K t₀) * D) = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (legendreShiftRInv _),
    legendreShiftR_inv_mul, mul_one, Matrix.mul_assoc, cancel, mul_one]

end Q484.Katz
