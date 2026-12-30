import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5Middle25 {I X J : Type} [Fintype I] [Fintype X]
    [DecidableEq I] [DecidableEq X] (paths : Finset J)
    (D : J → Matrix X I ℂ) (A : J → Matrix I X ℂ)
    (C C' : J → Matrix I I ℂ)
    (d a loss : J → ℝ) (direction localization : ℝ)
    (hd : ∀ j ∈ paths, ‖D j‖ ≤ d j)
    (ha : ∀ j ∈ paths, ‖A j‖ ≤ a j)
    (hc : ∀ j ∈ paths, ‖C j - C' j‖ ≤ loss j * (direction + localization)) :
    ‖(∑ j ∈ paths, D j * C j * A j) - (∑ j ∈ paths, D j * C' j * A j)‖ ≤
      (∑ j ∈ paths, d j * loss j * a j) * (direction + localization) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hd0 := (norm_nonneg _).trans (hd j hj)
  have hc0 := (norm_nonneg _).trans (hc j hj)
  calc
    _ ≤ ‖D j * (C j - C' j)‖ * ‖A j‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (d j * (loss j * (direction + localization))) * a j :=
      mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hd j hj) (hc j hj) (norm_nonneg _) hd0))
        (ha j hj) (norm_nonneg _) (mul_nonneg hd0 hc0)
    _ = _ := by ring

end Q484.Compression
