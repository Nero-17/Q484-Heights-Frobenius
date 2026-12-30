import Mathlib

namespace Q484.Quant

theorem ft15BoxLogCost (c₀ c m n k T C : ℕ) (H B overhead : ℝ)
    (hc : 0 < c₀) (hd : c = c₀ ^ k) (hm : 0 < m)
    (hH : 0 ≤ H) (hbound : H ≤ (m : ℝ) ^ C)
    (hlog : Real.log (c₀ : ℝ) ≤ B * Real.log (m : ℝ))
    (hbudget : (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ)) +
      ((n : ℝ) * Real.log ((k : ℝ) + 1) + (k : ℝ) * ((C : ℝ) * Real.log (m : ℝ)))) ≤
        overhead * Real.log 2) :
    ((c : ℝ) * (((k : ℝ) + 1) ^ n * H ^ k)) ^ T ≤ (2 : ℝ) ^ overhead := by
  subst c
  rw [Nat.cast_pow]
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcpos : 0 < (c₀ : ℝ) := by exact_mod_cast hc
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hH hbound k) (by positivity)) (by positivity)) T) ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)) _)
    (Nat.cast_nonneg T)) hbudget

end Q484.Quant
