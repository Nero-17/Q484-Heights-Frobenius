import Q484.Compression.FullStationDefs
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5Endpoint25 {m N : ℕ} {Y F : Type*} [Fintype Y] [DecidableEq Y]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (endpoint : Matrix Y Y ℂ →L[ℂ] ℂ) (weight : ℂ)
    (P Q : Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) :
    ‖A.submatrix id f * P * D.submatrix f id‖ ≤
      ‖A.submatrix id f‖ * ‖P‖ * ‖D.submatrix f id‖ ∧
    ‖weight * (endpoint (A.submatrix id f * P * D.submatrix f id) -
      endpoint (A.submatrix id f * Q * D.submatrix f id))‖ ≤
      (‖weight‖ * ‖endpoint‖ * ‖A.submatrix id f‖ * ‖D.submatrix f id‖) * ‖P - Q‖ := by
  have bound (M : Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) :
      ‖A.submatrix id f * M * D.submatrix f id‖ ≤
        ‖A.submatrix id f‖ * ‖M‖ * ‖D.submatrix f id‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  refine ⟨bound P, ?_⟩
  rw [norm_mul, ← map_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (mul_le_mul_of_nonneg_left (endpoint.le_opNorm _) (norm_nonneg weight)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bound (P - Q)) (norm_nonneg endpoint))
    (norm_nonneg weight)).trans ?_
  exact le_of_eq (by ring)

end Q484.Compression
