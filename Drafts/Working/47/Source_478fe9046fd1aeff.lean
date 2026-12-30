import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by

  dsimp only
  have hp : 0 < R := by linarith
  have hr20 : 1 ≤ R^20 := one_le_pow₀ hr
  have hd : 0 < (2:ℕ)^s := by positivity
  have hdn : (2:ℕ)^s ≤ N := by
    exact_mod_cast (show (2:ℝ)^s ≤ (N:ℝ) by nlinarith [show (0:ℝ) < 2^s by positivity])
  have hn := lt_of_lt_of_le hd hdn
  have hm : 0 < N / 2^s := Nat.div_pos hdn hd
  have hl := Nat.mul_div_le N (2^s)
  have hlow := log_le_log (show (0:ℝ) < ((2^s * (N / 2^s) : ℕ) : ℝ) by positivity)
    (show ((2^s * (N / 2^s) : ℕ) : ℝ) ≤ (N:ℝ) by exact_mod_cast hl)
  have hhigh := retentionLossBound hd hm hl
  have hub : R^20 ≤ 2 * ((N / 2^s : ℕ) : ℝ) := by
    have hlt : N < 2^s * (N / 2^s + 1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have hc : (N:ℝ) < (2:ℝ)^s * (((N / 2^s : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have h1 := lt_of_le_of_lt hgrid hc
    have h2 := lt_of_mul_lt_mul_left h1 (by positivity : (0:ℝ) ≤ 2^s)
    have h3 : (1:ℝ) ≤ ((N / 2^s : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N / 2^s from hm)
    linarith
  have hb : 1 / ((N / 2^s : ℕ) : ℝ) ≤ 2 / R^20 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have ht := hhigh.trans hb
  have hlog : 0 < log 2 := log_pos (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  all_goals
    unfold Real.logb
    push_cast at hlow ht ⊢
    rw [log_mul (by positivity) (by positivity), log_pow] at hlow ht
    rw [log_mul (by positivity) (by positivity), log_pow,
      log_mul (by positivity) (by positivity), log_pow]
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) q)]
  · have hq := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) q)
    field_simp at hq ⊢
    nlinarith
end Q484.MovingCompare
