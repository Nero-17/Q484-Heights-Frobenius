import Mathlib

namespace Q484.AtlasN6SubmeanBudget

theorem absorb : ∀ (M : ℕ) (P T E : ℝ), 0 ≤ P → 0 ≤ T → P ≤ (2 : ℝ) ^ ((M : ℝ) / 2) → T ≤ (M : ℝ) / 2 → E ≤ P * (2 : ℝ) ^ (-(M : ℝ)) → E ≤ (2 : ℝ) ^ (-T) := by
  intro M P T E _ _ hp ht he
  refine he.trans ((mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (2 : ℝ) ^ (-(M : ℝ)))).trans ?_)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem twoSources : ∀ (T E F : ℝ), 0 ≤ T → E ≤ (2 : ℝ) ^ (-(T + 1)) → F ≤ (2 : ℝ) ^ (-(T + 1)) → E + F ≤ (2 : ℝ) ^ (-T) := by
  intro T E F _ he hf
  have h : (2 : ℝ) ^ (-T) = (2 : ℝ) ^ (-(T + 1)) * 2 := by
    calc
      _ = (2 : ℝ) ^ (-(T + 1) + 1) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [h]
  linarith

end Q484.AtlasN6SubmeanBudget
