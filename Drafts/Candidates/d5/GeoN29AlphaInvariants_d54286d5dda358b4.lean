import Mathlib

namespace Q484.Height.GeoN29

theorem alphaInvariants : ∀ {E K H : Type} [Field E] [Algebra ℚ E] [Field K] [Algebra ℚ K]
    [AddCommGroup H] [Module K H] (τ : E →ₐ[ℚ] K) (σ : E ≃+* E)
    (u α : E) (r s c : ℚ) (d w : Module.Basis (Fin 2) K H)
    (Y : Matrix (Fin 2) (Fin 2) K)
    (sq : u ^ 2 = algebraMap ℚ E c)
    (pos : algebraMap ℚ K r + algebraMap ℚ K s * τ u = τ α)
    (neg : algebraMap ℚ K r - algebraMap ℚ K s * τ u = τ (σ α))
    (conj : Y = (d.toMatrix w).transpose * Matrix.diagonal ![τ α, τ (σ α)] *
      (w.toMatrix d).transpose),
    Y.trace = algebraMap ℚ K (2 * r) ∧ Y.det = algebraMap ℚ K (r ^ 2 - s ^ 2 * c) := by
  intro E K H _ _ _ _ _ _ τ σ u α r s c d w Y sq pos neg conj
  have inv : (w.toMatrix d).transpose * (d.toMatrix w).transpose = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  have square : τ u ^ 2 = algebraMap ℚ K c := by
    rw [← map_pow, sq, τ.commutes]
  have prod := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at prod
  rw [conj]
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, inv, one_mul]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← pos, ← neg, map_mul, map_ofNat]
    ring
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (w.toMatrix d).transpose.det,
      ← mul_assoc, prod, one_mul, Matrix.det_fin_two]
    simp [Matrix.diagonal_apply, ← pos, ← neg, map_sub, map_mul, map_pow, ← square]
    <;> ring

end Q484.Height.GeoN29
