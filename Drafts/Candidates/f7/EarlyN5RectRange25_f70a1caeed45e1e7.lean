import Mathlib

namespace Q484.Compression

theorem earlyN5RectRange25 {m N : ℕ} {Y F O : Type} [Fintype Y]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (inverse : D.submatrix f id * A.submatrix id f = 1)
    (out : Matrix O (Fin m → Fin N) ℂ) :
    let S := LinearMap.range (A.submatrix id f).mulVecLin
    (∀ input, (A.submatrix id f).mulVec input ∈ S) ∧
    (∀ (T : Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) (x : Y → ℂ),
      (A.submatrix id f * T * D.submatrix f id).mulVec x ∈ S) ∧
    (∀ input, (out * D.submatrix f id).mulVec ((A.submatrix id f).mulVec input) =
      out.mulVec input) ∧
    (∀ C : Matrix Y Y ℂ, (∀ input, C.mulVec ((A.submatrix id f).mulVec input) ∈ S) →
      ∀ x ∈ S, C.mulVec x ∈ S) := by
  intro S
  refine ⟨fun input => ⟨input, rfl⟩, ?_, ?_, ?_⟩
  · intro T x
    refine ⟨T.mulVec ((D.submatrix f id).mulVec x), ?_⟩
    change (A.submatrix id f).mulVec (T.mulVec ((D.submatrix f id).mulVec x)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · intro input
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, inverse, Matrix.mul_one]
  · rintro C h x ⟨input, rfl⟩
    exact h input

end Q484.Compression
