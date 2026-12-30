import Mathlib

namespace Q484.Tensor

theorem earlyN5FullGridDefect54 {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
    (axis : I ≃ X) (U V G E D P : Matrix X X ℂ) (d R : ℕ) (scale : ℝ)
    (hi : U * V = 1) (he : U * (G - E) * V = D + P)
    (hp : P.rank * R^40 ≤ (2*d+1) * Fintype.card X)
    (hs : 1 ≤ scale) (hb : (2*(d : ℝ)+1) * scale^18 ≤ (R : ℝ)^40) :
    U * (G - E) * V - D = P ∧
    G - E - V * D * U = V * P * U ∧
    (P.rank : ℝ) ≤ (1 / scale^18) * (Fintype.card X : ℝ) ∧
    ∀ A B : Matrix I I ℂ, A.reindex axis axis = G - E →
      B.reindex axis axis = V * D * U →
      (A - B).rank ≤ P.rank ∧
      ((A - B).rank : ℝ) ≤ (1 / scale^18) * (Fintype.card I : ℝ) := by
  have hv : V * U = 1 := mul_eq_one_comm.mp hi
  have hchar : U * (G - E) * V - D = P := by rw [he, add_comm, add_sub_cancel_right]
  have hphys : G - E - V * D * U = V * P * U := by
    rw [← hchar, Matrix.mul_sub, Matrix.sub_mul]
    simp only [← Matrix.mul_assoc, hv, Matrix.one_mul]
    rw [Matrix.mul_assoc (G - E) V U, hv, Matrix.mul_one]
  have hcast := (Nat.cast_le (α := ℝ)).mpr hp
  push_cast at hcast
  have hpos : 0 < scale := lt_of_lt_of_le zero_lt_one hs
  have hfrac : (P.rank : ℝ) ≤ (1 / scale^18) * (Fintype.card X : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 2*(d : ℝ)+1 by positivity)
    calc
      _ = (P.rank : ℝ) * ((2*(d : ℝ)+1) * scale^18) := by ring
      _ ≤ (P.rank : ℝ) * (R : ℝ)^40 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := hcast
  refine ⟨hchar, hphys, hfrac, ?_⟩
  intro A B ha hB
  have hdiff : (A - B).reindex axis axis = V * P * U := by
    rw [← hphys, ← ha, ← hB]
    rfl
  have hr : (A - B).rank ≤ P.rank := by
    rw [← Matrix.rank_reindex axis axis (A - B), hdiff]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine ⟨hr, ?_⟩
  rw [Fintype.card_congr axis]
  exact ((Nat.cast_le (α := ℝ)).mpr hr).trans hfrac

end Q484.Tensor
