import Mathlib

namespace Q484.Height.GeoN29

theorem stableLift {k L V H E D : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (α : E) (T₀ : Module.End k V)
    (F : H ≃ₗ[L] H) (R : H →ₗ[L] TensorProduct k L V)
    (stable : ∀ z, e.symm z = R (F.symm z))
    (comm : ∀ z, F (P (MulOpposite.op (ι α)) z) = P (MulOpposite.op (ι α)) (F z))
    (natural : ∀ z, T₀.baseChange L (R z) = R (P (MulOpposite.op (ι α)) z)) :
    ∀ x, e (T₀.baseChange L x) = P (MulOpposite.op (ι α)) (e x) := by
  have inv (z : H) :
      F.symm (P (MulOpposite.op (ι α)) z) = P (MulOpposite.op (ι α)) (F.symm z) := by
    apply F.injective
    rw [F.apply_symm_apply, comm, F.apply_symm_apply]
  intro x
  apply e.symm.injective
  rw [e.symm_apply_apply, stable, inv, ← natural, ← stable, e.symm_apply_apply]

end Q484.Height.GeoN29
