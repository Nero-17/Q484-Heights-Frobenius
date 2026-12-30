import Mathlib
namespace Q484.PackSeven

theorem bench18_B20 {ι : Type*} [Fintype ι]
    (c d w : ι → ℂ) (ε B : ℝ)
    (hc : ∀ i, ‖c i - d i‖ ≤ ε) (hw : ∀ i, ‖w i‖ ≤ B) :
    ‖(∑ i, c i * w i) - (∑ i, d i * w i)‖ ≤
      (Fintype.card ι : ℝ) * ε * B := by

  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖c i * w i - d i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ε * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hc i) (hw i) (norm_nonneg _) ((norm_nonneg _).trans (hc i))
    _ = _ := by simp [mul_assoc]
end Q484.PackSeven
