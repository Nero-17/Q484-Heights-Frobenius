import Mathlib

namespace Q484.AtlasN6HalfDecay

theorem halfDecay : ∀ (M : ℕ) (P : ℝ), 0 ≤ P → P * (2 / 3 : ℝ) ^ M ≤ P * (1 / 2 : ℝ) ^ (M / 2) := by
  intro M P hP
  apply mul_le_mul_of_nonneg_left _ hP
  calc
    _ ≤ (2 / 3 : ℝ) ^ (2 * (M / 2)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = ((2 / 3 : ℝ) ^ 2) ^ (M / 2) := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem halfDecayReal : ∀ (M : ℕ) (P : ℝ), 0 ≤ P → P * (2 / 3 : ℝ) ^ M ≤ P * (2 : ℝ) ^ (-((M / 2 : ℕ) : ℝ)) := by
  intro M P hP
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simpa only [one_div, inv_pow] using halfDecay M P hP

end Q484.AtlasN6HalfDecay
