import Mathlib

namespace Q484.Height.GeoN42

theorem boundaryDescent : ∀ {R H K X Y : Type} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup K] [Module R K]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (B : Submodule R X) (B' : Submodule R Y)
    (src : H ≃ₗ[R] (X ⧸ B)) (dst : K ≃ₗ[R] (Y ⧸ B'))
    (w : Module.Basis (Fin 2) R H) (target : Fin 2 → K)
    (x : Fin 2 → X) (y : Fin 2 → Y)
    (hx : ∀ i, src (w i) = Submodule.Quotient.mk (x i))
    (hy : ∀ i, dst (target i) = Submodule.Quotient.mk (y i))
    (cycles : X →ₗ[R] Y) (descend : B ≤ B'.comap cycles)
    (boundary : ∀ i, cycles (x i) - y i ∈ B'),
    let cover := dst.symm.toLinearMap.comp ((B.mapQ B' cycles descend).comp src.toLinearMap)
    (∀ i, cover (w i) = target i) ∧
    ∀ (other : X →ₗ[R] Y) (descend' : B ≤ B'.comap other),
      dst.symm.toLinearMap.comp ((B.mapQ B' other descend').comp src.toLinearMap) = cover ↔
      ∀ i, other (x i) - cycles (x i) ∈ B' := by
  intro R H K X Y _ _ _ _ _ _ _ _ _ B B' src dst w target x y hx hy cycles descend boundary
  dsimp only
  have eval (f : X →ₗ[R] Y) (hf : B ≤ B'.comap f) (i : Fin 2) :
      dst ((dst.symm.toLinearMap.comp ((B.mapQ B' f hf).comp src.toLinearMap)) (w i)) =
        Submodule.Quotient.mk (f (x i)) := by
    change dst (dst.symm (B.mapQ B' f hf (src (w i)))) = _
    rw [dst.apply_symm_apply, hx]
    rfl
  constructor
  · intro i
    apply dst.injective
    rw [eval, hy, Submodule.Quotient.eq]
    exact boundary i
  · intro other descend'
    constructor
    · intro same i
      have h := congrArg dst (LinearMap.congr_fun same (w i))
      rw [eval, eval, Submodule.Quotient.eq] at h
      exact h
    · intro diff
      apply w.ext
      intro i
      apply dst.injective
      rw [eval, eval, Submodule.Quotient.eq]
      exact diff i

end Q484.Height.GeoN42
