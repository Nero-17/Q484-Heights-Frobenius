import Q484.Compression.KronRank

namespace Q484.Tensor
open scoped Kronecker

theorem earlyN5PassiveGrid63 {F Z Y X : Type} [Fintype F] [Fintype Z] [DecidableEq Z]
    [Fintype Y] [DecidableEq Y] [Fintype X]
    (axis : Z × F ≃ Y) (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (hav : A * V = 1)
    (G E W D U P : Matrix F F ℂ) (scale : ℝ)
    (hphys : G - E - W * D * U = W * P * U)
    (hfrac : (P.rank : ℝ) ≤ (1 / scale^18) * (Fintype.card F : ℝ)) :
    let lift := fun M : Matrix F F ℂ =>
      ((1 : Matrix Z Z ℂ) ⊗ₖ M).reindex axis axis
    let old := V * lift (G - E) * A
    let ideal := V * lift (W * D * U) * A
    old - ideal = V * lift (W * P * U) * A ∧
    (old - ideal).rank ≤ Fintype.card Z * P.rank ∧
    ((old - ideal).rank : ℝ) ≤ (1 / scale^18) * (Fintype.card X : ℝ) := by
  intro lift old ideal
  have he : lift (G - E) - lift (W * D * U) = lift (W * P * U) := by
    rw [← hphys]
    ext i j : 1
    change (1 : Matrix Z Z ℂ) (axis.symm i).1 (axis.symm j).1 *
        (G - E) (axis.symm i).2 (axis.symm j).2 -
      (1 : Matrix Z Z ℂ) (axis.symm i).1 (axis.symm j).1 *
        (W * D * U) (axis.symm i).2 (axis.symm j).2 = _
    exact (mul_sub _ _ _).symm
  have hd : old - ideal = V * lift (W * P * U) * A := by
    unfold old ideal
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, he]
  have hr : (old - ideal).rank ≤ Fintype.card Z * P.rank := by
    rw [hd]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    unfold lift
    rw [Matrix.rank_reindex]
    exact (Q484.Compression.rank_kronecker_le _ _).trans
      (Nat.mul_le_mul (1 : Matrix Z Z ℂ).rank_le_card_width
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
  have hc := Matrix.rank_mul_le_left A V
  rw [hav, Matrix.rank_one] at hc
  have hs := (Fintype.card_congr axis).le.trans (hc.trans A.rank_le_card_width)
  rw [Fintype.card_prod] at hs
  refine ⟨hd, hr, ((Nat.cast_le (α := ℝ)).mpr hr).trans ?_⟩
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ Fintype.card Z)).trans ?_
  rw [mul_left_comm, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hs) (by positivity)

end Q484.Tensor
