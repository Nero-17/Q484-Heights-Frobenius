import Q484.Compression.FullStation
import Q484.Compression.Model
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Q484.Compression
open scoped Kronecker Matrix.Norms.L2Operator

theorem earlyN5LiftProjection25 {H : ℕ} {I X E S : Type}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype E] [DecidableEq E]
    (e : I ≃ Fin H × X) (A B : Matrix X X ℂ)
    (i : Matrix I X ℂ) (p : Matrix X I ℂ) (hp : p * i = 1)
    (T : S → Matrix X X ℂ) (w : List S)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ)
    (M correction : Matrix I I ℂ) :
    distinguishedLift e (A + B) = distinguishedLift e A + distinguishedLift e B ∧
    distinguishedLift e (A * B) = distinguishedLift e A * distinguishedLift e B ∧
    ‖out * p * (M + correction) * (i * input) - out * (w.map T).prod * input‖ ≤
      ‖out * p‖ * ‖M + correction - (w.map fun s => i * T s * p).prod‖ * ‖i * input‖ := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    simp only [distinguishedLift, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.add_apply, mul_add, Matrix.kronecker]
  · unfold distinguishedLift
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · rw [← padded_chain i p hp T w out input, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

end Q484.Compression
