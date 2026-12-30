import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by

  let D : ℕ := 2^s
  have hd : 0 < D := by unfold D; positivity
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have hg : (D : ℝ) * R^20 ≤ N := by simpa [D] using hgrid
  have hr' : 1 ≤ R^20 := one_le_pow₀ hr
  have hdn : D ≤ N := by
    exact_mod_cast (show (D:ℝ) ≤ N from le_trans (by simpa using mul_le_mul_of_nonneg_left hr' hd'.le) hg)
  have hm : 0 < N / D := Nat.div_pos hdn hd
  have hm' : (1:ℝ) ≤ (N / D : ℕ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) < (N / D : ℕ) := by linarith
  have hmul := Nat.mul_div_le N D
  have upper := retentionLossBound hd hm hmul
  have lower := log_le_log (show (0:ℝ) < ((D * (N / D) : ℕ) : ℝ) by positivity)
    (show ((D * (N / D) : ℕ) : ℝ) ≤ N by exact_mod_cast hmul)
  have hnext : N < D * (N / D + 1) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ N hd
  have hn' : (N:ℝ) < (D:ℝ) * ((N / D : ℕ) + (1:ℝ)) := by exact_mod_cast hnext
  have hrr := lt_of_mul_lt_mul_left (hg.trans_lt hn') hd'.le
  have hb : 1 / ((N / D : ℕ) : ℝ) ≤ 2 / R^20 := by
    rw [div_le_div_iff₀ hm0 (by linarith : (0:ℝ) < R^20)]
    linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hn : 0 < N := lt_of_lt_of_le hd hdn
  dsimp only
  change 0 < H * (N / D)^q ∧ _
  refine ⟨by positivity, ?_⟩
  have he : logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 ((H*(N / D)^q : ℕ) : ℝ)) =
      (q:ℝ) * (log (N:ℝ) - log ((D * (N / D) : ℕ) : ℝ)) / log 2 := by
    simp only [Real.logb, Nat.cast_mul, Nat.cast_pow]
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul hd'.ne' hm0.ne', log_pow, log_pow]
    have hdlog : log (D:ℝ) = s * log 2 := by simp [D, log_pow]
    rw [hdlog]
    field_simp
    <;> ring
  rw [he]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr lower)) hl.le
  · calc
      _ ≤ (q:ℝ) * (2 / R^20) / log 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (upper.trans hb) (by positivity)) hl.le
      _ = _ := by ring
end Q484.MovingCompare
