import Mathlib

namespace Q484.TraceFull
open scoped Matrix.Norms.L2Operator

theorem n4RectangularEntryBound :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (budget : ℝ),
      ‖A‖ ≤ budget → ∀ i j, ‖A i j‖ ≤ budget := by
  intro ι κ fi fk dk A budget hA i j
  let x : EuclideanSpace ℂ κ := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hx : ‖x‖ = 1 := by
    have he : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [x]
      · intro a _ ha
        simp [x, Pi.single_apply, ha]
    nlinarith [norm_nonneg x]
  let y := (EuclideanSpace.equiv ι ℂ).symm (Matrix.mulVec A x)
  have hy : y i = A i j := by
    simp [y, x, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hy]
  calc
    ‖y i‖ ≤ ‖y‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun l _ => sq_nonneg ‖y l‖) (Finset.mem_univ i)
    _ ≤ ‖A‖ * ‖x‖ := Matrix.l2_opNorm_mulVec A x
    _ ≤ budget := by simpa only [hx, mul_one] using hA

end Q484.TraceFull
