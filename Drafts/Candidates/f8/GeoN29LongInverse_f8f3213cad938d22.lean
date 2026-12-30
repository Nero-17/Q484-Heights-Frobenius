import Mathlib

namespace Q484.Height.GeoN29

theorem longInverse : ∀ {k L V H S : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    (v : (k × k) ≃ₗ[k] V) (w : Module.Basis (Fin 2) L H)
    (g : H ≃ₗ[L] TensorProduct k L V)
    (s : S) (C B : S → Matrix (Fin 2) (Fin 2) L)
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (U W : Matrix (Fin 2) (Fin 2) L) (m : ℕ) (j : J m),
    U * W = 1 → C s * B s = 1 →
    (LinearMap.toMatrix w (((Module.Basis.finTwoProd k).map v).baseChange L)
      g.toLinearMap).transpose = W ^ m * A m j →
    A m j = U ^ m * B s →
    (LinearMap.toMatrix w (((Module.Basis.finTwoProd k).map v).baseChange L)
      g.toLinearMap).transpose = B s ∧
    (LinearMap.toMatrix (((Module.Basis.finTwoProd k).map v).baseChange L) w
      g.symm.toLinearMap).transpose = C s := by
  intro k L V H S _ _ _ _ _ _ _ v w g s C B J A U W m j right pair normalized reading
  have left : W * U = 1 := mul_eq_one_comm.mp right
  rw [reading, ← mul_assoc, pow_mul_pow_eq_one m left, one_mul] at normalized
  refine ⟨normalized, ?_⟩
  have comp : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by
    ext z
    simp
  have inverse : B s *
      (LinearMap.toMatrix (((Module.Basis.finTwoProd k).map v).baseChange L) w
        g.symm.toLinearMap).transpose = 1 := by
    rw [← normalized, ← Matrix.transpose_mul,
      ← LinearMap.toMatrix_comp w (((Module.Basis.finTwoProd k).map v).baseChange L) w, comp]
    simp
  exact (left_inv_eq_right_inv pair inverse).symm

end Q484.Height.GeoN29
