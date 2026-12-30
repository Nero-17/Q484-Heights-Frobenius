import Q484.MixedFull.RestoreBox
import Q484.Arch.JetOperator

open Q484.Arch
namespace Q484.Mixed
set_option maxHeartbeats 900000

theorem u10BoxZNorm :
  ∀ {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (inv : Matrix I X ℂ) (basis : Matrix X I ℂ) (A err : Matrix X X ℂ)
    (B Z : Matrix I I ℂ) (U V H ε W : ℝ),
    0 ≤ U → 0 ≤ V → 0 ≤ H → 0 ≤ ε → 0 ≤ W →
    inv * (A - err) * basis = B + Z →
    (∀ i x, ‖inv i x‖ ≤ U) →
    (∀ x j, ‖basis x j‖ ≤ V) →
    (∀ x y, ‖A x y‖ ≤ H) →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤
      (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * U * (H + ε) * V + W) := by
  intro X I _ _ _ _ inv basis A err B Z U V H ε W hu hv hh he hw cut hInv hBasis hA hErr hB
  have entry (x y : X) : ‖(A - err) x y‖ ≤ H + ε := by
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (hA x y) ((operator_entry err x y).trans hErr))
  have first (i : I) (y : X) :
      ‖(inv * (A - err)) i y‖ ≤ (Fintype.card X : ℝ) * (U * (H + ε)) := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x : X, U * (H + ε) := by
        refine Finset.sum_le_sum ?_
        intro x _
        rw [norm_mul]
        exact mul_le_mul (hInv i x) (entry x y) (norm_nonneg _) hu
      _ = _ := by simp
  refine jetMatrix_opNorm_le Z (by positivity) ?_
  intro i j
  have second : ‖(inv * (A - err) * basis) i j‖ ≤
      (Fintype.card X : ℝ)^2 * U * (H + ε) * V := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _y : X, (Fintype.card X : ℝ) * (U * (H + ε)) * V := by
        refine Finset.sum_le_sum ?_
        intro y _
        rw [norm_mul]
        exact mul_le_mul (first i y) (hBasis y j) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have eq : Z = inv * (A - err) * basis - B := by
    rw [cut, add_comm B Z, add_sub_cancel_right]
  rw [eq, Matrix.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add second ((operator_entry B i j).trans hB))

end Q484.Mixed
