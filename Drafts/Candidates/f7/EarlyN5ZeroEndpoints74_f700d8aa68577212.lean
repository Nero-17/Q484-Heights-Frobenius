import Q484.Smooth.SliceEmbedding
import Q484.Smooth.CoordBounds

namespace Q484.Smooth

theorem earlyN5ZeroEndpoints74 {K F : Type} [Field K] {H m N s k : ℕ}
    (σ : K →+* ℂ) (f : (Fin k → Fin N) ↪ F)
    (out : Matrix (sliceEndpoint H m N s) F K)
    (input : Matrix F (sliceEndpoint H m N s) K) :
    let g := gridEmbed N s m H
    let A := coordIn g * out.map σ
    let D := input.map σ * coordOut g
    A.submatrix g f = (out.map σ).submatrix id f ∧
    D.submatrix f g = (input.map σ).submatrix f id ∧
    ∀ y, y ∉ Set.range g → (∀ j, A y j = 0) ∧ (∀ j, D j y = 0) := by
  intro g A D
  refine ⟨?_, ?_, ?_⟩
  · ext i j : 1
    change A (g i) (f j) = out.map σ i (f j)
    rw [← coordOut_mul_apply g A i (f j)]
    unfold A
    rw [← Matrix.mul_assoc, coord_left, Matrix.one_mul]
  · ext i j : 1
    change D (f i) (g j) = input.map σ (f i) j
    rw [← mul_coordIn_apply g D (f i) j]
    unfold D
    rw [Matrix.mul_assoc, coord_left, Matrix.mul_one]
  · intro y hy
    have h : ∀ a, y ≠ g a := fun a eq => hy ⟨a, eq.symm⟩
    constructor
    · intro j
      simp [A, Matrix.mul_apply, coordIn, h]
    · intro j
      simp [D, Matrix.mul_apply, coordOut, h]

end Q484.Smooth
