import Q484.Criterion.PairedModel
namespace Q484.TraceFull
open scoped Classical
theorem n50SecondActualPairedPrice : ∀ (A : ℝ) (U degree : ℕ) (Terms : Type) [Fintype Terms], 3 ≤ U → degree ≤ 2^U → (Fintype.card Terms : ℝ) ≤ (2 : ℝ)^((A+2)*(U:ℝ)) → 3 * (Real.log (Fintype.card (Q484.Criterion.PairedIndex (2^U) degree Terms)) / Real.log 2) ≤ (3 * ((⌈max 1 (A+2)⌉₊ : ℝ) + 3)) * (U : ℝ) := by
  intro A U degree Terms instTerms hu hd ht
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (Fintype.card (Q484.Criterion.PairedIndex (2^U) degree Terms) : ℝ) =
      2 * (2 * (2:ℝ)^U * degree + 1) * Fintype.card Terms := by
    simp only [Q484.Criterion.PairedIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [hc]
  by_cases hz : Fintype.card Terms = 0
  · simp only [hz, Nat.cast_zero, mul_zero, Real.log_zero, zero_div]
    positivity
  have hp : 0 < Fintype.card Terms := Nat.pos_of_ne_zero hz
  have hf : 2 * (2 * (2:ℝ)^U * degree + 1) ≤ (2:ℝ)^(3*U) := by
    have hd' : (degree:ℝ) ≤ (2:ℝ)^U := by exact_mod_cast hd
    have he : 8 ≤ (2:ℝ)^U := by
      calc
        _ = (2:ℝ)^3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hu
    rw [show 3*U = U+U+U by omega, pow_add, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hd' (show 0 ≤ (2:ℝ)^U by positivity),
      mul_le_mul_of_nonneg_right he (sq_nonneg ((2:ℝ)^U))]
  have hlog := Real.log_le_log (by positivity) (mul_le_mul hf ht (by positivity) (by positivity))
  conv_rhs at hlog => rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  push_cast at hlog
  have ha : A+2 ≤ (⌈max 1 (A+2)⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hdiv := (div_le_iff₀ h2).2 (hlog.trans (show (3:ℝ)*U*Real.log 2 + (A+2)*U*Real.log 2 ≤
      (((⌈max 1 (A+2)⌉₊ : ℝ)+3)*U) * Real.log 2 by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ h2.le
    nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) U)]))
  linarith
end Q484.TraceFull
