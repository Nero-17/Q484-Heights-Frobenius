import GeoN29Decomposition
import GeoN29CentralSquare

namespace Q484.Height.GeoN29

theorem centralAssembly {E D : Type} [Field E] [DivisionRing D] [Algebra ℚ E] [Algebra ℚ D]
    [Algebra.IsCentral ℚ D] (dimE : Module.finrank ℚ E = 2) (dimD : Module.finrank ℚ D = 4)
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (nontriv : σ ≠ RingEquiv.refl E)
    (inv : Function.Involutive σ) (j : D) (hj : j ≠ 0)
    (swap : ∀ x, j * ι x = ι (σ x) * j) :
    ∃ q : ℚ, q ≠ 0 ∧ j ^ 2 = algebraMap ℚ D q := by
  exact centralSquare ι.toRingHom σ inv j hj swap
    (decomposition dimE dimD ι σ nontriv j hj swap)

end Q484.Height.GeoN29
