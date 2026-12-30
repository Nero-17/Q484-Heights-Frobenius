import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  let D : ℕ := 2^s
  let M : ℕ := ⌊R^20⌋₊
  have hd : 0 < D := by unfold D; positivity
  have hr' : 1 ≤ R^20 := one_le_pow₀ hr
  have hm : 0 < M := Nat.floor_pos.mpr hr'
  have hf : (M : ℝ) ≤ R^20 := Nat.floor_le (by linarith)
  have ht : R^20 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdm : D*M ≤ N := by
    have hh : (D : ℝ) * M ≤ N := (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ D)).trans (by simpa [D] using hgrid)
    exact_mod_cast hh
  have hn : 0 < N := lt_of_lt_of_le (Nat.mul_pos hd hm) hdm
  have hp : 0 < N / D := lt_of_lt_of_le hm ((Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hdm))
  have hlog := retentionLossBound hd hm hdm
  have hlo : log ((D * (N / D) : ℕ) : ℝ) ≤ log (N : ℝ) := log_le_log (by positivity) (by exact_mod_cast Nat.mul_div_le N D)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hR : 0 < R^20 := by linarith
  have hbound : 1 / (M : ℝ) ≤ 2 / R^20 := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < M) hR]
    have : (1:ℝ) ≤ M := by exact_mod_cast hm
    linarith
  change 0 < H * (N / D)^q ∧ _
  refine ⟨by positivity, ?_⟩
  have he : logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 ((H*(N/D)^q : ℕ) : ℝ)) = (q:ℝ) * (log (N:ℝ) - log ((D * (N/D) : ℕ) : ℝ)) / log 2 := by
    simp only [Real.logb, Nat.cast_mul, Nat.cast_pow]
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow]
    have hdlog : log (D : ℝ) = (s:ℝ) * log 2 := by simp [D, log_pow]
    rw [hdlog]
    field_simp
    <;> ring
  dsimp only
  rw [he]
  refine ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlo)) h2.le, ?_⟩
  calc
    _ ≤ (q:ℝ) * (2 / R^20) / log 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog.trans hbound) (by positivity)) h2.le
    _ = _ := by ring
end Q484.MovingCompare
