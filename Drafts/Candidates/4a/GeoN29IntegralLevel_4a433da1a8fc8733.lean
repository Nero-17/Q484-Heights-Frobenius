import Mathlib

namespace Q484.Height.GeoN29

theorem integralLevel {R V D : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (I : Ideal R) (w₀ : Module.Basis (Fin 2) R V) (β : D) (T : D → Module.End R V)
    (H : ℕ → Type) [∀ n, AddCommGroup (H n)] [∀ n, Module (R ⧸ I^(n+1)) (H n)]
    (e : ∀ n, TensorProduct R (R ⧸ I^(n+1)) V ≃ₗ[R ⧸ I^(n+1)] H n)
    (pull : ∀ n, D → Module.End (R ⧸ I^(n+1)) (H n))
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)))
    (natural : ∀ n i, pull n β (e n (TensorProduct.tmul R 1 (w₀ i))) =
      e n (TensorProduct.tmul R 1 (T β (w₀ i))))
    (rows : ∀ n, Z n = (LinearMap.toMatrix ((w₀.baseChange (R ⧸ I^(n+1))).map (e n))
      ((w₀.baseChange (R ⧸ I^(n+1))).map (e n)) (pull n β)).transpose) :
    ∀ n : ℕ, (LinearMap.toMatrix w₀ w₀ (T β)).transpose.map
      (Ideal.Quotient.mk (I^(n+1))) = Z n := by
  intro n
  rw [rows n]
  ext i j
  change algebraMap R (R ⧸ I^(n+1)) (w₀.repr (T β (w₀ i)) j) =
    (w₀.baseChange (R ⧸ I^(n+1))).repr
      ((e n).symm (pull n β (e n ((w₀.baseChange (R ⧸ I^(n+1))) i)))) j
  rw [Module.Basis.baseChange_apply, natural n i, (e n).symm_apply_apply,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

end Q484.Height.GeoN29
