import Mathlib

namespace Q484.AtlasN6SubmeanApply

theorem fromLogBudget : ∀ (absorb : ∀ (M : ℕ) (P T E : ℝ), 0 ≤ P → 0 ≤ T → P ≤ (2 : ℝ) ^ ((M : ℝ) / 2) → T ≤ (M : ℝ) / 2 → E ≤ P * (2 : ℝ) ^ (-(M : ℝ)) → E ≤ (2 : ℝ) ^ (-T)),
  ∀ (M g : ℕ) (C C' m η c T E : ℝ), 0 < M → 0 < C → 0 < η → 0 ≤ T →
    Real.log C + (g : ℝ) * Real.log (M : ℝ) - Real.log η + C' * m * η ^ (-c) ≤ (M : ℝ) / 2 * Real.log 2 →
    T ≤ (M : ℝ) / 2 →
    E ≤ C * (M : ℝ) ^ g * η⁻¹ * Real.exp (C' * m * η ^ (-c)) * (2 : ℝ) ^ (-(M : ℝ)) →
    E ≤ (2 : ℝ) ^ (-T) := by
  intro absorb M g C C' m η c T E hM hC hη hT hbudget ht he
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  refine absorb M (C * (M : ℝ) ^ g * η⁻¹ * Real.exp (C' * m * η ^ (-c))) T E
    (by positivity) hT ?_ ht he
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_inv,
      Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  simpa only [sub_eq_add_neg] using hbudget

end Q484.AtlasN6SubmeanApply
