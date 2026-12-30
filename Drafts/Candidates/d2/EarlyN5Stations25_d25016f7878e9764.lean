import Mathlib

namespace Q484.Unnumbered20

/-- Words may vary with the station; none is the single correction. -/
theorem earlyN5Stations25 {s : ℕ} {W : Fin s → Type}
    (words : ∀ j, Finset (W j)) (R : ℝ) (length : ∀ j, W j → ℕ)
    (K : ℕ) (count : ∀ j, ((words j).card : ℝ) ≤ 3 * R)
    (bounded : ∀ j, ∀ w ∈ words j, length j w ≤ K) :
    (Fintype.card (∀ j, Option (↥(words j))) : ℝ) ≤ (3 * R + 1)^s ∧
    ∀ choice : ∀ j, Option (↥(words j)),
      (∑ j, (choice j).elim 1 (fun w => length j w.val)) ≤ s * max 1 K := by
  classical
  constructor
  · rw [Fintype.card_pi, Nat.cast_prod]
    calc
      _ ≤ ∏ _j : Fin s, (3 * R + 1) := by
        apply Finset.prod_le_prod
        · exact fun _ _ => Nat.cast_nonneg _
        · intro j _
          rw [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one]
          linarith only [count j]
      _ = _ := by simp
  · intro choice
    calc
      _ ≤ ∑ _j : Fin s, max 1 K := by
        apply Finset.sum_le_sum
        intro j _
        cases choice j with
        | none => exact le_max_left _ _
        | some w => exact (bounded j w.val w.property).trans (le_max_right _ _)
      _ = _ := by simp

end Q484.Unnumbered20
