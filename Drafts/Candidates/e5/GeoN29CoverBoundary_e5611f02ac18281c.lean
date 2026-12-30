import Mathlib

namespace Q484.Height.GeoN29

theorem coverBoundary {R H K D C V W : Type} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup K] [Module R K]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (B : Submodule R V) (B' : Submodule R W)
    (cycles : V →ₗ[R] W) (descend : B ≤ B'.comap cycles)
    (src : H ≃ₗ[R] (V ⧸ B)) (dst : K ≃ₗ[R] (W ⧸ B'))
    (refineMap : H ≃ₗ[R] K) (coverMap : H →ₗ[R] K)
    (β : D) (pull : D → Module.End R H)
    (actual : pull β = refineMap.symm.toLinearMap.comp coverMap)
    (homology : coverMap = dst.symm.toLinearMap.comp
      ((B.mapQ B' cycles descend).comp src.toLinearMap))
    (image : D → C → C) (finite : C → H) (refined : C → K)
    (sourceCycle : C → V) (targetCycle : C → W)
    (sourceClass : ∀ z, src (finite z) = Submodule.Quotient.mk (sourceCycle z))
    (targetClass : ∀ z, dst (refined z) = Submodule.Quotient.mk (targetCycle z))
    (boundary : ∀ z, cycles (sourceCycle z) - targetCycle (image β z) ∈ B') :
    ∀ z, refineMap (pull β (finite z)) = refined (image β z) := by
  intro z
  rw [actual]
  change refineMap (refineMap.symm (coverMap (finite z))) = _
  rw [refineMap.apply_symm_apply, homology]
  apply dst.injective
  change dst (dst.symm (B.mapQ B' cycles descend (src (finite z)))) = _
  rw [dst.apply_symm_apply, sourceClass, targetClass]
  change (Submodule.Quotient.mk (cycles (sourceCycle z)) : W ⧸ B') =
    Submodule.Quotient.mk (targetCycle (image β z))
  rw [Submodule.Quotient.eq]
  exact boundary z

end Q484.Height.GeoN29
