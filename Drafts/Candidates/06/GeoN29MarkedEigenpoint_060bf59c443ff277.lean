import GeoN29MarkedScalarRows

namespace Q484.Height.GeoN29

theorem markedEigenpoint : ∀ {R L V H D A M : Type} [CommRing R] [Field L] [Algebra R L]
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
      e (TensorProduct.tmul R (1 : L) (T β (w₀ i)))),
    (LinearMap.toMatrix w₀ w₀ (T β)).transpose.map (algebraMap R L) = ρ (inclD β) ∧
    ∀ (x : H) (μ : L), P (MulOpposite.op (inclD β)) x = μ • x ↔
      Matrix.vecMul (w.repr x)
        ((LinearMap.toMatrix w₀ w₀ (T β)).transpose.map (algebraMap R L)) =
        w.repr (μ • x) := by
  intro R L V H D A M _ _ _ _ _ _ _ _ _ w₀ β T e w frame inclD P ρ rows pull c₀ actual₀ compatible
  have read := markedScalarRows w₀ β T e w frame inclD P ρ rows pull c₀ actual₀ compatible
  refine ⟨read, ?_⟩
  intro x μ
  rw [read, rows, Matrix.vecMul_transpose, LinearMap.toMatrix_mulVec_repr]
  exact w.equivFun.injective.eq_iff.symm

end Q484.Height.GeoN29
