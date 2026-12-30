import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  let M := ⌊R^20⌋₊
  have hr1 : 1 ≤ R^20 := one_le_pow₀ hr
  have hm : 0 < M := Nat.floor_pos.mpr hr1
  have hf : (M:ℝ) ≤ R^20 := Nat.floor_le (by linarith)
  have hfm : R^20 < (M:ℝ) + 1 := Nat.lt_floor_add_one _
  have hd : 0 < (2:ℕ)^s := by positivity
  have hg : (2:ℕ)^s * M ≤ N := by exact_mod_cast (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 2^s)).trans hgrid
  have hdN : 2^s ≤ N := le_trans (by simpa using Nat.mul_le_mul_left (2^s) hm) hg
  have hn : 0 < N := hd.trans_le hdN
  have hq : 0 < N / 2^s := Nat.div_pos hdN hd
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlow := log_le_log (show (0:ℝ) < (((2:ℕ)^s * (N / 2^s) : ℕ) : ℝ) by positivity) (show (((2:ℕ)^s * (N / 2^s) : ℕ) : ℝ) ≤ (N:ℝ) by exact_mod_cast Nat.mul_div_le N (2^s))
  have hu := retentionLossBound hd hm hg
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hmu : 1 / (M:ℝ) ≤ 2 / R^20 := (div_le_div_iff₀ (by positivity) (by linarith)).mpr (by linarith)
  dsimp only
  refine ⟨by positivity, ?_⟩
  have he : logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 ((H * (N / 2^s)^q : ℕ) : ℝ)) = (q:ℝ) * (log N - log (((2:ℕ)^s * (N / 2^s) : ℕ) : ℝ)) / log 2 := by
    simp only [Real.logb, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    field_simp
    <;> ring
  rw [he]
  refine ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlow)) hl.le, ?_⟩
  calc
    _ ≤ (q:ℝ) * (2 / R^20) / log 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu.trans hmu) (by positivity)) hl.le
    _ = _ := by ring
end Q484.MovingCompare
