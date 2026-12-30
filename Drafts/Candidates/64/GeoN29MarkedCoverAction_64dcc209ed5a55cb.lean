import Mathlib

namespace Q484.Height.GeoN29

theorem markedCoverAction : ∀ {R H K D L M : Type} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup K] [Module R K]
    (w : Module.Basis (Fin 2) R H) (β : D) (pull : D → Module.End R H)
    (refineMap : H ≃ₗ[R] K) (cover : L → M → H →ₗ[R] K)
    (iw : L) (jw : M)
    (marked : ∀ i, refineMap (pull β (w i)) = cover iw jw (w i)),
    pull β = refineMap.symm.toLinearMap.comp (cover iw jw) := by
  intro R H K D L M _ _ _ _ _ w β pull refineMap cover iw jw marked
  apply w.ext
  intro i
  change pull β (w i) = refineMap.symm (cover iw jw (w i))
  rw [← marked i, refineMap.symm_apply_apply]

end Q484.Height.GeoN29
