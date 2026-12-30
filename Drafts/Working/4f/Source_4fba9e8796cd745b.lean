import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by

  dsimp only
  have hd : 0 < (2:ℕ)^s := by positivity
  have hR : 1 ≤ R^20 := one_le_pow₀ hr
  have hdn : (2:ℕ)^s ≤ N := by
    exact_mod_cast (show (2:ℝ)^s ≤ N from le_trans (le_mul_of_one_le_right (by positivity) hR) hgrid)
  have hn := lt_of_lt_of_le hd hdn
  have hm : 0 < N / 2^s := Nat.div_pos hdn hd
  have hm' : (1:ℝ) ≤ ↑(N / 2^s) := by exact_mod_cast hm
  have hlt : N < 2^s * (N / 2^s + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div N (2^s)
    have := Nat.mod_lt N hd
    omega
  have hlt' : (N:ℝ) < 2^s * ((↑(N / 2^s):ℝ) + 1) := by exact_mod_cast hlt
  have hsize := lt_of_mul_lt_mul_left (hgrid.trans_lt hlt') (by positivity : (0:ℝ) ≤ 2^s)
  have hup := retentionLossBound hd hm (Nat.mul_div_le N (2^s))
  have hlo := Real.log_le_log (by positivity : (0:ℝ) < ↑((2:ℕ)^s * (N / 2^s)))
    (show (↑((2:ℕ)^s * (N / 2^s)):ℝ) ≤ N by exact_mod_cast Nat.mul_div_le N (2^s))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : 1 / (↑(N / 2^s):ℝ) ≤ 2 / R^20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hu := hup.trans hbound
  push_cast at hu hlo ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hu hlo
  refine ⟨by positivity, ?_, ?_⟩
  · unfold Real.logb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) q)]
  · unfold Real.logb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hp := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q)
    field_simp at hp ⊢
    nlinarith

end Q484.MovingCompare
