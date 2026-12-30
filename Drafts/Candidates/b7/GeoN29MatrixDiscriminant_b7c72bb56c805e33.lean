import Mathlib

namespace Q484.Height.GeoN29

theorem matrixDiscriminant {E D L : Type} [Field E] [DivisionRing D] [Field L]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    (ι : E →ₐ[ℚ] D) (R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L)
    (τ : E →ₐ[ℚ] L) (u : E) (a : L) (c : ℚ)
    (diag : R (ι u) = Matrix.diagonal ![a,-a]) (value : τ u = a)
    (hc : c ≠ 0) (square : u ^ 2 = algebraMap ℚ E c) :
    (R (ι u)).trace = 0 ∧ (R (ι u)).det = algebraMap ℚ L (-c) ∧
    (R (ι u)).trace ^ 2 - 4 * (R (ι u)).det = algebraMap ℚ L (4 * c) ∧
    (R (ι u)).trace ^ 2 ≠ 4 * (R (ι u)).det := by
  have image : a ^ 2 = algebraMap ℚ L c := by
    rw [← value, ← map_pow, square, τ.commutes]
  have tr : (R (ι u)).trace = 0 := by
    rw [diag]
    simp [Matrix.trace, Fin.sum_univ_two]
  have det : (R (ι u)).det = algebraMap ℚ L (-c) := by
    rw [diag, Matrix.det_fin_two, map_neg, ← image]
    simp [Matrix.diagonal_apply, pow_two]
  have disc : (R (ι u)).trace ^ 2 - 4 * (R (ι u)).det = algebraMap ℚ L (4 * c) := by
    rw [tr, det, map_neg, map_mul]
    norm_num
  have nz : algebraMap ℚ L (4 * c) ≠ 0 :=
    (map_ne_zero (algebraMap ℚ L)).mpr (mul_ne_zero (by norm_num) hc)
  exact ⟨tr, det, disc, sub_ne_zero.mp (disc.trans_ne nz)⟩

end Q484.Height.GeoN29
