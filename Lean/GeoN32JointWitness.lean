import GeoN29TraceZero
import GeoN30SwapWitness
import GeoN29CentralAssembly
import GeoN29Decomposition

namespace Q484.Height.GeoN32

theorem jointWitness {E D : Type} [Field E] [DivisionRing D] [Algebra ℚ E] [Algebra ℚ D]
    [Algebra.IsCentral ℚ D] (dimE : Module.finrank ℚ E = 2) (dimD : Module.finrank ℚ D = 4)
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (nontriv : σ ≠ RingEquiv.refl E)
    (inv : Function.Involutive σ) :
    ∃ (u : E) (j : D) (q : ℚ), u ≠ 0 ∧ σ u = -u ∧ j ≠ 0 ∧
      (∀ x : E, j * ι x = ι (σ x) * j) ∧ q ≠ 0 ∧ j ^ 2 = algebraMap ℚ D q ∧
      ∀ d : D, ∃ x y : E, d = ι x + ι y * j := by
  let _ : CharZero E := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ E).injective
    simpa only [map_natCast] using h⟩
  have moved : ∃ x : E, σ x ≠ x := by
    by_contra! h
    apply nontriv
    ext x
    exact h x
  obtain ⟨u,hu,hs,_,_⟩ := GeoN29.traceZeroEigenvalues σ inv moved (RingHom.id E)
  obtain ⟨j,hj,swap⟩ := GeoN30.swapWitness dimE ι σ u hu hs
  obtain ⟨q,hq,sq⟩ := GeoN29.centralAssembly dimE dimD ι σ nontriv inv j hj swap
  exact ⟨u,j,q,hu,hs,hj,swap,hq,sq,GeoN29.decomposition dimE dimD ι σ nontriv j hj swap⟩

end Q484.Height.GeoN32
