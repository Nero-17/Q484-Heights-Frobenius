import Mathlib

namespace Q484.Tensor

theorem ft15FourierCost :
    ∀ (d k L N T : ℕ), 0 < N →
    (N : ℝ) ^ (d * k * L) * (T.factorial : ℝ) ≤
      Real.exp ((d : ℝ) * k * L * Real.log N + (T : ℝ) * Real.log T) := by
  intro d k L N T hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht : (T.factorial : ℝ) ≤ Real.exp ((T : ℝ) * Real.log T) := by
    by_cases h : T = 0
    · simp [h]
    have hT : 0 < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [← Real.log_pow, Real.exp_log (pow_pos hT T)]
    exact_mod_cast Nat.factorial_le_pow T
  rw [Real.exp_add, show (d : ℝ) * k * L = ((d * k * L : ℕ) : ℝ) by simp only [Nat.cast_mul],
    ← Real.log_pow, Real.exp_log (pow_pos hn _)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem ft15FourierBudget :
    ∀ (d k L N T : ℕ) (P A err : ℝ), 0 < N → 0 ≤ A →
    err ≤ A * (2 : ℝ) ^ (-30 * P) →
    Real.exp ((d : ℝ) * k * L * Real.log N + (T : ℝ) * Real.log T) * A ≤
      (2 : ℝ) ^ (29 * P) →
    (N : ℝ) ^ (d * k * L) * (T.factorial : ℝ) * err ≤ (2 : ℝ) ^ (-P) := by
  intro d k L N T P A err hN hA he hb
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (N : ℝ) ^ (d * k * L) * (T.factorial : ℝ))).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (ft15FourierCost d k L N T hN) hA).trans hb)
    (by positivity : 0 ≤ (2 : ℝ) ^ (-30 * P))).trans ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 29 * P + -30 * P = -P by ring]

end Q484.Tensor
