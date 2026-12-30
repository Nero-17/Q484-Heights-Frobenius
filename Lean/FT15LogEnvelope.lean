import Mathlib

namespace Q484.Quant

theorem ft15LogEnvelope (m n k T C : ℕ) (B overhead : ℝ) (hm : 2 ≤ m)
    (hscale : (T : ℝ) * k * (B + n + C) * Real.log (m : ℝ) ≤ overhead * Real.log 2) :
    (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ)) +
      ((n : ℝ) * Real.log ((k : ℝ) + 1) + (k : ℝ) * ((C : ℝ) * Real.log (m : ℝ)))) ≤
        overhead * Real.log 2 := by
  have hnat : k + 1 ≤ m ^ k := by
    have ht : k < 2 ^ k := Nat.lt_two_pow_self
    exact (Nat.succ_le_of_lt ht).trans (Nat.pow_le_pow_left hm k)
  have hk : (k : ℝ) + 1 ≤ (m : ℝ) ^ k := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity : 0 < (k : ℝ) + 1) hk
  rw [Real.log_pow] at hlog
  refine le_trans ?_ hscale
  calc
    _ ≤ (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ)) +
        ((n : ℝ) * ((k : ℝ) * Real.log (m : ℝ)) +
          (k : ℝ) * ((C : ℝ) * Real.log (m : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n))
          le_rfl)) (Nat.cast_nonneg T)
    _ = _ := by ring

end Q484.Quant
