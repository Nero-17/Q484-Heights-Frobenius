import Mathlib

namespace Q484.Height.GeoN29

theorem normalizedPull : ∀ {k L V H : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    (v : (k × k) ≃ₗ[k] V) (w : Module.Basis (Fin 2) L H)
    (g : H ≃ₗ[L] TensorProduct k L V) (F : H ≃ₗ[L] H)
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (r : ∀ m, J m → H →ₗ[L] TensorProduct k L V)
    (U W : Matrix (Fin 2) (Fin 2) L) (m : ℕ) (j : J m),
    U * W = 1 →
    U = (LinearMap.toMatrix w w F.toLinearMap).transpose →
    A m j = (LinearMap.toMatrix w (((Module.Basis.finTwoProd k).map v).baseChange L)
      (r m j)).transpose →
    g.toLinearMap = (r m j).comp (F.symm.toLinearMap ^ m) →
    (LinearMap.toMatrix w (((Module.Basis.finTwoProd k).map v).baseChange L)
      g.toLinearMap).transpose = W ^ m * A m j := by
  intro k L V H _ _ _ _ _ _ _ v w g F J A r U W m j right forward rows intrinsic
  have comp : F.toLinearMap.comp F.symm.toLinearMap = LinearMap.id := by
    ext x
    simp
  have left : (LinearMap.toMatrix w w F.symm.toLinearMap).transpose * U = 1 := by
    rw [forward, ← Matrix.transpose_mul, ← LinearMap.toMatrix_comp w w w, comp]
    simp
  have inverse := left_inv_eq_right_inv left right
  rw [intrinsic, LinearMap.toMatrix_comp w w
    (((Module.Basis.finTwoProd k).map v).baseChange L), Matrix.transpose_mul,
    ← LinearMap.toMatrix_pow, Matrix.transpose_pow, inverse, rows]

end Q484.Height.GeoN29
