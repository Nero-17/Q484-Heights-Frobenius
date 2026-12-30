import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by

  let M := ⌊R^20⌋₊
  have hrp : 1 ≤ R^20 := one_le_pow₀ hr
  have hm : 0 < M := Nat.floor_pos.mpr hrp
  have hm' : (M:ℝ) ≤ R^20 := Nat.floor_le (by linarith)
  have hh : R^20 < (M:ℝ) + 1 := Nat.lt_floor_add_one _
  have hD : 0 < (2:ℕ)^s := by positivity
  have hDM : (2:ℕ)^s * M ≤ N := by exact_mod_cast (mul_le_mul_of_nonneg_left hm' (show (0:ℝ) ≤ 2^s by positivity)).trans hgrid
  have hdN : (2:ℕ)^s ≤ N := le_trans (Nat.le_mul_of_pos_right _ hm) hDM
  have hn : 0 < N := hD.trans_le hdN
  have hdiv : 0 < N / 2^s := Nat.div_pos hdN hD
  have hb := retentionLossBound hD hm hDM
  have hlow := log_le_log (show 0 < (((2^s * (N / 2^s) : ℕ)) : ℝ) by positivity) (show ((2^s * (N / 2^s) : ℕ) : ℝ) ≤ N by exact_mod_cast Nat.mul_div_le N (2^s))
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have he : 1 / (M:ℝ) ≤ 2 / R^20 := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have : (1:ℝ) ≤ M := by exact_mod_cast hm
    linarith
  have hq : (0:ℝ) ≤ q := by positivity
  dsimp only
  refine ⟨by positivity, ?_⟩
  have heq : logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 ((H*(N / 2^s)^q : ℕ) : ℝ)) = (q:ℝ) * (log N - log ((2^s * (N / 2^s) : ℕ) : ℝ)) / log 2 := by
    simp only [logb, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    field_simp
    <;> ring
  rw [heq]
  refine ⟨div_nonneg (mul_nonneg hq (sub_nonneg.mpr hlow)) hlog.le, ?_⟩
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb.trans he) hq) hlog.le)
  exact le_of_eq (by ring)
end Q484.MovingCompare
