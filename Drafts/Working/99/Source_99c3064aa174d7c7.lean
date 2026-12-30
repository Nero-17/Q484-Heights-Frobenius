import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  dsimp only
  have hR : 1 ≤ R ^ 20 := one_le_pow₀ hr
  have hd : 0 < (2:ℕ)^s := by positivity
  have hdn : (2:ℕ)^s ≤ N := by
    exact_mod_cast (show (2:ℝ)^s ≤ N from le_trans (le_mul_of_one_le_right (by positivity) hR) hgrid)
  have hn := hd.trans_le hdn
  have ht : 0 < N / 2^s := Nat.div_pos hdn hd
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hm : 0 < ⌊R^20⌋₊ := Nat.floor_pos.mpr hR
  have hf := Nat.floor_le (show 0 ≤ R^20 by linarith)
  have hf' := Nat.lt_floor_add_one (R^20)
  have hb : (2:ℕ)^s * ⌊R^20⌋₊ ≤ N := by
    exact_mod_cast (le_trans (mul_le_mul_of_nonneg_left hf (show 0 ≤ (2:ℝ)^s by positivity)) hgrid)
  have he := retentionLossBound hd hm hb
  have h0 := log_le_log (show (0:ℝ) < ↑((2:ℕ)^s * (N / 2^s)) by positivity)
    (show (↑((2:ℕ)^s * (N / 2^s)) : ℝ) ≤ N by exact_mod_cast Nat.mul_div_le N ((2:ℕ)^s))
  have h2 : 1 / (⌊R^20⌋₊ : ℝ) ≤ 2 / R^20 := by
    apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
    have : (1:ℝ) ≤ ⌊R^20⌋₊ := by exact_mod_cast hm
    linarith
  refine ⟨by positivity, ?_⟩
  rw [logb, logb]
  simp only [Nat.cast_mul, Nat.cast_pow] at he h0 ⊢
  rw [log_mul (by positivity) (by positivity), log_pow] at he h0
  rw [log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_pow]
  have hq : (0:ℝ) ≤ q := by positivity
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left h0 hq]
  · have hq' := mul_le_mul_of_nonneg_left (he.trans h2) hq
    have hp : 0 < R^20 := by linarith
    field_simp at hq' ⊢
    linarith
end Q484.MovingCompare
