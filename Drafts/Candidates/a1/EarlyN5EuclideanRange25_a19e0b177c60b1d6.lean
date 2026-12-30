import Mathlib

namespace Q484.Compression

theorem earlyN5EuclideanRange25 {m N : ℕ} {Y F : Type} [Fintype Y]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) :
    let S := (LinearMap.range (A.submatrix id f).mulVecLin).comap
      (WithLp.linearEquiv 2 ℂ (Y → ℂ)).toLinearMap
    (∀ input : EuclideanSpace ℂ (Fin m → Fin N),
      (A.submatrix id f).toEuclideanLin input ∈ S) ∧
    (∀ (T : Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) (x : EuclideanSpace ℂ Y),
      (A.submatrix id f * T * D.submatrix f id).toEuclideanLin.toContinuousLinearMap x ∈ S) ∧
    (∀ C : Matrix Y Y ℂ,
      (∀ input, C.mulVec ((A.submatrix id f).mulVec input) ∈
        LinearMap.range (A.submatrix id f).mulVecLin) →
      ∀ x ∈ S, C.toEuclideanLin.toContinuousLinearMap x ∈ S) := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro input
    exact ⟨WithLp.ofLp input, rfl⟩
  · intro T x
    refine ⟨T.mulVec ((D.submatrix f id).mulVec (WithLp.ofLp x)), ?_⟩
    change (A.submatrix id f).mulVec (T.mulVec ((D.submatrix f id).mulVec (WithLp.ofLp x))) =
      (A.submatrix id f * T * D.submatrix f id).mulVec (WithLp.ofLp x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · intro C h x hx
    change WithLp.ofLp x ∈ LinearMap.range (A.submatrix id f).mulVecLin at hx
    obtain ⟨input, hi⟩ := hx
    change C.mulVec (WithLp.ofLp x) ∈ LinearMap.range (A.submatrix id f).mulVecLin
    rw [← hi]
    exact h input

end Q484.Compression
