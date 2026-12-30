import Mathlib

namespace Q484.Height.GeoN29

theorem levelCoverRows {R H K D : Type} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup K] [Module R K]
    (a : (R × R) ≃ₗ[R] H) (refineMap : H ≃ₗ[R] K) (coverMap : H →ₗ[R] K)
    (β : D) (pull : D → Module.End R H)
    (actual : pull β = refineMap.symm.toLinearMap.comp coverMap)
    (w : Module.Basis (Fin 2) R H) (frame : w = (Module.Basis.finTwoProd R).map a) :
    (!![((a.trans refineMap).symm (coverMap (a (1,0)))).1,
        ((a.trans refineMap).symm (coverMap (a (1,0)))).2;
        ((a.trans refineMap).symm (coverMap (a (0,1)))).1,
        ((a.trans refineMap).symm (coverMap (a (0,1)))).2] :
        Matrix (Fin 2) (Fin 2) R) =
      (LinearMap.toMatrix w w (pull β)).transpose := by
  rw [actual, frame]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Q484.Height.GeoN29
