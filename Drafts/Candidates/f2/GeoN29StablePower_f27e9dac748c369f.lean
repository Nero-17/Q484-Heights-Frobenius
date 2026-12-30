import GeoN29StableRows

namespace Q484.Height.GeoN29

theorem stablePower {k L V H E D : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (α : E) (T₀ : Module.End k V)
    (b : Module.Basis (Fin 2) k V) (w : Module.Basis (Fin 2) L H)
    (f : Module.End L H) (F : ℕ → H ≃ₗ[L] H)
    (power : ∀ m, (F m).toLinearMap = f ^ m)
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (G X Y U : Matrix (Fin 2) (Fin 2) L)
    (hx : X = (LinearMap.toMatrix (b.baseChange L) (b.baseChange L) (T₀.baseChange L)).transpose)
    (hy : Y = (LinearMap.toMatrix w w (P (MulOpposite.op (ι α)))).transpose)
    (hu : U = (LinearMap.toMatrix w w f).transpose)
    (read : ∀ m (j : J m), A m j * G =
      U ^ m * (LinearMap.toMatrix w (b.baseChange L) e.symm.toLinearMap).transpose)
    (event : Commute Y U ∧ ∃ m, ∃ j : J m, A m j * G * X = Y * (A m j * G)) :
    ∀ x, e (T₀.baseChange L x) = P (MulOpposite.op (ι α)) (e x) := by
  obtain ⟨comm, m, j, square⟩ := event
  have mat : U ^ m = (LinearMap.toMatrix w w (F m).toLinearMap).transpose := by
    rw [power, ← LinearMap.toMatrix_pow, Matrix.transpose_pow, hu]
  refine stableRows ι P e α T₀ (F m) (e.symm.toLinearMap.comp (F m).toLinearMap)
    b w X Y (A m j * G) (U ^ m) ?_ hx hy ?_ mat (comm.pow_right m) square
  · intro z
    simp
  · rw [read m j, mat, LinearMap.toMatrix_comp w w (b.baseChange L), Matrix.transpose_mul]

end Q484.Height.GeoN29
