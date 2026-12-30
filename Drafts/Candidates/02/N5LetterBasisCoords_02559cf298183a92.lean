import Mathlib

namespace Q484.Compression

theorem n5LetterBasisCoords {I X J E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [AddCommGroup E] [Module ℂ E] (basis : Module.Basis I ℂ E)
    (R : Matrix I X ℂ) (C : Matrix X I ℂ)
    (letter : Bool → J → Module.End ℂ E) (M : Bool → J → Matrix X X ℂ)
    (h : ∀ b j i, letter b j (basis i) =
      ∑ x : X, C x i • (∑ y : X, M b j y x • (∑ z : I, R z y • basis z))) :
    ∀ b j, LinearMap.toMatrix basis basis (letter b j) = R * M b j * C := by
  intro b j
  ext t i
  rw [LinearMap.toMatrix_apply, h b j i, ← basis.coord_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, map_sum, smul_eq_mul, Matrix.mul_apply, mul_comm]
  apply congrArg (fun w : ℂ => w * C x i)
  apply Finset.sum_congr rfl
  intro y _
  have hc : basis.coord t (∑ z : I, R z y • basis z) = R t y := by
    rw [map_sum]
    simp [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  rw [map_smul, hc, smul_eq_mul, mul_comm]

end Q484.Compression
