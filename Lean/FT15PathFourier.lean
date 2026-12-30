import Mathlib

namespace Q484.Tensor

theorem ft15PathFourier : ∀ {X : Type} (L : List X) (t d k L₁ N T : ℕ)
    (P B overhead loss : ℝ), 1 ≤ B →
    (d : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T ≤
      (loss - overhead) * Real.log 2 →
    loss + (L.length + (t : ℝ) * (L.length + 1)) * (Real.log B / Real.log 2) ≤ 29 * P →
    Real.exp ((d : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T) *
      (2 : ℝ) ^ overhead ≤ (2 : ℝ) ^ loss ∧
    B ^ L.length * (B ^ (L.length + 1)) ^ t ≤ (2 : ℝ) ^ (29 * P - loss) := by
  intro X L t d k L₁ N T P B overhead loss hB hf hp
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  · have h := mul_le_mul_of_nonneg_right hp h2.le
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ h2.ne'] at h
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2), Nat.cast_add, Nat.cast_one]
    linarith

end Q484.Tensor
