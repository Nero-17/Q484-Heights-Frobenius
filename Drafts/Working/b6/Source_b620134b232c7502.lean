import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by

  dsimp only
  have hR : 1 ≤ R^20 := one_le_pow₀ hr
  have hd : 0 < (2:ℕ)^s := by positivity
  have hn : 2^s ≤ N := by exact_mod_cast (show (2:ℝ)^s ≤ N from le_trans (le_mul_of_one_le_right (by positivity) hR) hgrid)
  have ht := Nat.div_pos hn hd
  have hn' : 0 < N := hd.trans_le hn
  have ht' : 0 < ((N / 2^s : ℕ) : ℝ) := by exact_mod_cast ht
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hm : (2:ℝ)^s * ((N / 2^s : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N (2^s)
  have hb : (N:ℝ) < (2:ℝ)^s * (((N / 2^s : ℕ) : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ N hd
  have hh : R^20 ≤ 2 * ((N / 2^s : ℕ) : ℝ) := by
    have h1 : (1:ℝ) ≤ ((N / 2^s : ℕ) : ℝ) := by exact_mod_cast ht
    have := (mul_lt_mul_iff_right₀ (show 0 < (2:ℝ)^s by positivity)).mp (hgrid.trans_lt hb)
    linarith
  have hlo := log_le_log (by positivity) hm
  have hhi := log_le_sub_one_of_pos (show 0 < (N:ℝ) / ((2:ℝ)^s * ((N / 2^s : ℕ) : ℝ)) by positivity)
  rw [log_div (by positivity) (by positivity)] at hhi
  have hbound : log N - log ((2:ℝ)^s * ((N / 2^s : ℕ) : ℝ)) ≤ 2/R^20 := by
    refine hhi.trans (le_trans ?_ (show 1 / ((N / 2^s : ℕ) : ℝ) ≤ 2 / R^20 from (div_le_div_iff₀ ht' (by positivity)).mpr (by linarith)))
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    convert hb.le using 1
    field_simp
    <;> ring
  rw [log_mul (by positivity) (by positivity), log_pow] at hlo hbound
  refine ⟨by positivity, ?_⟩
  simp only [logb, Nat.cast_mul, Nat.cast_pow, log_mul (by positivity : (H:ℝ) ≠ 0) (by positivity : (N:ℝ)^q ≠ 0), log_mul (by positivity : (H:ℝ) ≠ 0) (by positivity : ((N / 2^s : ℕ) : ℝ)^q ≠ 0), log_pow]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) q)]
  · have he := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) q)
    field_simp at he ⊢
    nlinarith
end Q484.MovingCompare
