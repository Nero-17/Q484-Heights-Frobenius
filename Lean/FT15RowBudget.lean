import Mathlib

namespace Q484.Quant

theorem ft15RowBudget {ι S K : Type} [Fintype ι] [Field K]
    (τ : K) (U : S → Matrix ι ι K) (m : ℝ) (hm : 2 ≤ m) (C k : ℕ)
    (hτ : ∀ φ : K →+* ℂ, ‖φ τ‖ ≤ m ^ C)
    (hU : ∀ (φ : K →+* ℂ) σ i j, ‖φ (U σ i j)‖ ≤ m ^ C) :
    ∃ H : ℝ, 0 ≤ H ∧ (∀ φ : K →+* ℂ, ‖φ τ‖ ≤ H) ∧
      (∀ (φ : K →+* ℂ) σ i, (∑ j, ‖φ (U σ i j)‖) ≤ H) ∧
      H ^ k ≤ m ^ ((Fintype.card ι + C) * k) := by
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hc : (Fintype.card ι : ℝ) ≤ m ^ Fintype.card ι := by
    have hnat : Fintype.card ι ≤ 2 ^ Fintype.card ι := Nat.lt_two_pow_self.le
    calc
      _ ≤ (2 : ℝ) ^ Fintype.card ι := by exact_mod_cast hnat
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hm _
  refine ⟨m ^ (Fintype.card ι + C), by positivity, ?_, ?_, ?_⟩
  · intro φ
    exact (hτ φ).trans (pow_le_pow_right₀ hm1 (Nat.le_add_left _ _))
  · intro φ σ i
    rw [pow_add]
    calc
      _ ≤ ∑ _j : ι, m ^ C := Finset.sum_le_sum fun j _ => hU φ σ i j
      _ = (Fintype.card ι : ℝ) * m ^ C := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [pow_mul]

end Q484.Quant
