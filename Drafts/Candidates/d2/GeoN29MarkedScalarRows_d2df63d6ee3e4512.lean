import Mathlib

namespace Q484.Height.GeoN29

theorem markedScalarRows {R L V H D A M : Type} [CommRing R] [Field L] [Algebra R L]
    [AddCommGroup V] [Module R V] [AddCommGroup H] [Module L H]
    [Ring D] [DivisionRing A]
    (w₀ : Module.Basis (Fin 2) R V) (β : D) (T : D → Module.End R V)
    (e : TensorProduct R L V ≃ₗ[L] H) (w : Module.Basis (Fin 2) L H)
    (frame : w = (w₀.baseChange L).map e)
    (inclD : D →+* A) (P : Aᵐᵒᵖ →+* Module.End L H)
    (ρ : A → Matrix (Fin 2) (Fin 2) L)
    (rows : ∀ d, ρ d = (LinearMap.toMatrix w w (P (MulOpposite.op d))).transpose)
    (pull : M → Module.End L H) (c₀ : M)
    (actual₀ : pull c₀ = P (MulOpposite.op (inclD β)))
    (compatible : ∀ i : Fin 2, pull c₀ (e (TensorProduct.tmul R (1 : L) (w₀ i))) =
      e (TensorProduct.tmul R (1 : L) (T β (w₀ i)))) :
    (LinearMap.toMatrix w₀ w₀ (T β)).transpose.map (algebraMap R L) =
      ρ (inclD β) := by
  rw [rows, ← actual₀, frame]
  ext i j
  change algebraMap R L (w₀.repr (T β (w₀ i)) j) =
    (w₀.baseChange L).repr (e.symm (pull c₀ (e ((w₀.baseChange L) i)))) j
  rw [Module.Basis.baseChange_apply, compatible, e.symm_apply_apply,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

end Q484.Height.GeoN29
