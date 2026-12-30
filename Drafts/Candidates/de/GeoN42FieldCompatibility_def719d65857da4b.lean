import Mathlib

namespace Q484.Height.GeoN42

theorem fieldCompatibility : ∀ {R L V H C K D M : Type} [CommRing R] [Field L] [Algebra R L]
    [AddCommGroup V] [Module R V] [AddCommGroup H] [Module L H]
    [AddCommGroup C] [Module R C] [AddCommGroup K] [Module L K]
    (w₀ : Module.Basis (Fin 2) R V) (β : D) (T : D → Module.End R V)
    (e : TensorProduct R L V ≃ₗ[L] H) (pull : M → Module.End L H) (c₀ : M)
    (refine : V ≃ₗ[R] C) (refineL : H ≃ₗ[L] K) (extend : C → K)
    (cover : V →ₗ[R] C) (coverL : H →ₗ[L] K)
    (integral : T β = refine.symm.toLinearMap.comp cover)
    (fieldPull : pull c₀ = refineL.symm.toLinearMap.comp coverL)
    (refines : ∀ x, refineL (e (TensorProduct.tmul R (1 : L) x)) = extend (refine x))
    (pulls : ∀ x, coverL (e (TensorProduct.tmul R (1 : L) x)) = extend (cover x)),
    ∀ i : Fin 2, pull c₀ (e (TensorProduct.tmul R (1 : L) (w₀ i))) =
      e (TensorProduct.tmul R (1 : L) (T β (w₀ i))) := by
  intro R L V H C K D M _ _ _ _ _ _ _ _ _ _ _ w₀ β T e pull c₀ refine refineL extend
    cover coverL integral fieldPull refines pulls i
  apply refineL.injective
  rw [refines, fieldPull, integral]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, pulls]

end Q484.Height.GeoN42
