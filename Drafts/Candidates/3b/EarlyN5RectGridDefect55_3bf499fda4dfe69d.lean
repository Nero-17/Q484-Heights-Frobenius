import Mathlib

namespace Q484.Tensor

theorem earlyN5RectGridDefect55 {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (V C : Matrix X Y ℂ) (A R : Matrix Y X ℂ)
    (U W G E D P : Matrix Y Y ℂ) (scale : ℝ)
    (old ideal : Matrix X X ℂ)
    (hrc : R * C = 1)
    (hphys : G - E - W * D * U = W * P * U)
    (hfrac : (P.rank : ℝ) ≤ (1 / scale^18) * (Fintype.card Y : ℝ))
    (ho : old = V * (G - E) * A) (hi : ideal = V * (W * D * U) * A) :
    Fintype.card Y ≤ Fintype.card X ∧
    old - ideal = V * (G - E - W * D * U) * A ∧
    old - ideal = V * (W * P * U) * A ∧
    ideal - old = -(V * (W * P * U) * A) ∧
    (old - ideal).rank ≤ P.rank ∧
    ((old - ideal).rank : ℝ) ≤ (1 / scale^18) * (Fintype.card X : ℝ) := by
  have hc := Matrix.rank_mul_le_left R C
  rw [hrc, Matrix.rank_one] at hc
  have hcard := hc.trans R.rank_le_card_width
  have hd : old - ideal = V * (G - E - W * D * U) * A := by
    rw [ho, hi, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have he := hd.trans (congrArg (fun Z : Matrix Y Y ℂ => V * Z * A) hphys)
  have hr : (old - ideal).rank ≤ P.rank := by
    rw [he]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
  refine ⟨hcard, hd, he, ?_, hr, ?_⟩
  · rw [← he, neg_sub]
  · exact ((Nat.cast_le (α := ℝ)).mpr hr).trans (hfrac.trans
      (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hcard) (by positivity)))

end Q484.Tensor
