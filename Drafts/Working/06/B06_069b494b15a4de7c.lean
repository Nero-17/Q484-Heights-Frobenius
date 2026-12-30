import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  let M := N / 2^s
  have hd : 0 < (2:ℕ)^s := by positivity
  have hR : 1 ≤ R^20 := one_le_pow₀ hr
  have hdN : (2:ℕ)^s ≤ N := by
    have h : (2:ℝ)^s ≤ N := le_trans (le_mul_of_one_le_right (by positivity) hR) hgrid
    exact_mod_cast h
  have hm : 0 < M := Nat.div_pos hdN hd
  have hN := lt_of_lt_of_le hd hdN
  have hlo : (2:ℕ)^s * M ≤ N := Nat.mul_div_le N _
  have hhi : N < (2:ℕ)^s * (M+1) := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hd]
    exact Nat.lt_succ_self M
  have hhiR : (N:ℝ) < (2:ℝ)^s * ((M:ℝ)+1) := by exact_mod_cast hhi
  have hb : R^20 ≤ 2*(M:ℝ) := by
    have h := (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^s)).mp (lt_of_le_of_lt hgrid hhiR)
    have hm1 : (1:ℝ) ≤ M := by exact_mod_cast hm
    linarith
  have hlog := retentionLossBound hd hm hlo
  have hl := Real.log_le_log (by positivity : (0:ℝ) < (((2:ℕ)^s * M : ℕ) : ℝ)) (by exact_mod_cast hlo : (((2:ℕ)^s * M : ℕ) : ℝ) ≤ N)
  push_cast at hlog hl
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRp : 0 < R^20 := by linarith
  have hh : 1 / (M:ℝ) ≤ 2 / R^20 := by
    rw [div_le_div_iff₀ (by positivity) hRp]
    simpa using hb
  have he : logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 ((H*M^q : ℕ) : ℝ)) =
      (q:ℝ) * (log N - log ((2:ℝ)^s * M)) / log 2 := by
    unfold Real.logb
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    field_simp
    ring
  change 0 < H*M^q ∧ _
  refine ⟨by positivity, ?_⟩
  dsimp only
  rw [he]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hl)) h2.le
  · calc
      _ ≤ (q:ℝ) * (2 / R^20) / log 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog.trans hh) (by positivity)) h2.le
      _ = _ := by ring

end Q484.MovingCompare
