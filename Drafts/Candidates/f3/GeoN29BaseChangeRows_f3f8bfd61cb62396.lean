import Mathlib

namespace Q484.Height.GeoN29

theorem baseChangeRows {k L V : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 2) k V) (T₀ : Module.End k V) :
    (LinearMap.toMatrix b b T₀).transpose.map (algebraMap k L) =
      (LinearMap.toMatrix (b.baseChange L) (b.baseChange L) (T₀.baseChange L)).transpose := by
  ext i j
  simp [LinearMap.toMatrix_apply, Algebra.smul_def]

end Q484.Height.GeoN29
