import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by

  dsimp only
  have hr1 : 1 ≤ R^20 := one_le_pow₀ hr
  have hr0 : 0 < R^20 := by linarith
  have hm : 0 < ⌊R^20⌋₊ := Nat.floor_pos.mpr hr1
  have hd : 0 < (2:ℕ)^s := by positivity
  have hd' : (2:ℕ)^s * ⌊R^20⌋₊ ≤ N := by
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le hr0.le) (show (0:ℝ) ≤ 2^s by positivity)).trans hgrid
  have hdN : (2:ℕ)^s ≤ N := (Nat.le_mul_of_pos_right _ hm).trans hd'
  have hn := hd.trans_le hdN
  have ht := Nat.div_pos hdN hd
  have hl := retentionLossBound hd hm hd'
  have hlow := Real.log_le_log (show (0:ℝ) < (((2:ℕ)^s * (N / 2^s) : ℕ) : ℝ) by positivity) (show (((2:ℕ)^s * (N / 2^s) : ℕ) : ℝ) ≤ N by exact_mod_cast Nat.mul_div_le N ((2:ℕ)^s))
  push_cast at hl hlow ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl hlow
  have hm' : (1:ℝ) ≤ ⌊R^20⌋₊ := by exact_mod_cast hm
  have hub : 1 / (⌊R^20⌋₊ : ℝ) ≤ 2 / R^20 := by
    apply (div_le_div_iff₀ (by positivity) hr0).mpr
    linarith [Nat.lt_floor_add_one (R^20)]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by positivity, ?_⟩
  unfold Real.logb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) q)]
  · have h := mul_le_mul_of_nonneg_left (hl.trans hub) (Nat.cast_nonneg (α := ℝ) q)
    rw [← mul_div_assoc, le_div_iff₀ hr0] at h
    field_simp
    linarith
end Q484.MovingCompare
