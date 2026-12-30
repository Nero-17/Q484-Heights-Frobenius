import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5RectEmptyEndpoints58 {X V O H : Type}
    [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [Fintype O] [DecidableEq O] [Fintype H] [DecidableEq H]
    (i : Matrix V X ℂ) (p : Matrix X V ℂ) (hp : p * i = 1)
    (c : ℂ) (left : Matrix O V ℂ) (right : Matrix V H ℂ)
    (outMap : Matrix O X ℂ) (inMap : Matrix X H ℂ) :
    let err := c • (i * (1 : Matrix X X ℂ) * p - (1 : Matrix V V ℂ))
    ‖left * err * right‖ ≤ (‖left‖ * (‖c‖ * ‖i * p - 1‖)) * ‖right‖ ∧
    outMap * p * err * right = 0 ∧
    left * err * (i * inMap) = 0 ∧
    outMap * p * err * (i * inMap) = 0 := by
  intro err
  have hleft : p * err = 0 := by
    dsimp only [err]
    rw [Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc,
      hp, Matrix.one_mul, Matrix.mul_one, sub_self, smul_zero]
  have hright : err * i = 0 := by
    dsimp only [err]
    rw [Matrix.mul_one, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc,
      hp, Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.l2_opNorm_mul _ _).trans ?_) (norm_nonneg _))
    dsimp only [err]
    rw [Matrix.mul_one, norm_smul]
  · rw [Matrix.mul_assoc outMap p, hleft, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc left err, hright, Matrix.mul_zero, Matrix.zero_mul]
  · rw [Matrix.mul_assoc outMap p, hleft, Matrix.mul_zero, Matrix.zero_mul]

end Q484.Compression
