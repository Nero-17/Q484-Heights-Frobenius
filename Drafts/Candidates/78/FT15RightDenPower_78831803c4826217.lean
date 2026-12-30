import Mathlib

namespace Q484.Quant

theorem ft15RightDenPower : ∀ {α : Type} (full : Finset α) (J m c₀ : ℕ) (coeffBits : ℝ),
    0 < c₀ →
    let T := J + full.card * (m - 1)
    (T : ℝ) * Real.log (c₀ : ℝ) ≤ coeffBits * Real.log 2 →
    0 < c₀ ^ T ∧ ((c₀ ^ T : ℕ) : ℝ) ≤ (2 : ℝ) ^ coeffBits := by
  intro α full J m c₀ coeffBits hc T hcost
  refine ⟨pow_pos hc T, ?_⟩
  have hcpos : 0 < (c₀ : ℝ) := by exact_mod_cast hc
  rw [Nat.cast_pow]
  apply (Real.log_le_log_iff (pow_pos hcpos T) (by positivity)).mp
  rw [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact hcost

end Q484.Quant
