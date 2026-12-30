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
  have hdN : (2:ℕ)^s ≤ N := by
    exact_mod_cast (show (2:ℝ)^s ≤ (N:ℝ) by nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^s by positivity) (sub_nonneg.mpr hR)])
  have hn := lt_of_lt_of_le hd hdN
  have hm : 0 < N / 2^s := Nat.div_pos hdN hd
  have hlow := Nat.mul_div_le N (2^s)
  have hhigh : N < 2^s * (N / 2^s + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div N (2^s)
    have := Nat.mod_lt N hd
    omega
  have hc : (N:ℝ) < (2:ℝ)^s * (((N / 2^s : ℕ):ℝ) + 1) := by exact_mod_cast hhigh
  have hm1 : (1:ℝ) ≤ ((N / 2^s : ℕ):ℝ) := by exact_mod_cast hm
  have hsize : R^20 ≤ 2 * ((N / 2^s : ℕ):ℝ) := by
    have := lt_of_mul_lt_mul_left (lt_of_le_of_lt hgrid hc) (show 0 ≤ (2:ℝ)^s by positivity)
    linarith
  have hu := retentionLossBound (N := N) hd hm hlow
  have hl := Real.log_le_log (show (0:ℝ) < ((2^s * (N / 2^s) : ℕ):ℝ) by positivity) (show ((2^s * (N / 2^s) : ℕ):ℝ) ≤ N by exact_mod_cast hlow)
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hb : 1 / ((N / 2^s : ℕ):ℝ) ≤ 2 / R^20 := (div_le_div_iff₀ (by positivity) (by linarith)).mpr (by linarith)
  refine ⟨by positivity, ?_⟩
  have he : logb 2 ((H*N^q : ℕ):ℝ) - ((q:ℝ)*s + logb 2 ((H*(N / 2^s)^q : ℕ):ℝ)) = (q:ℝ) * (log N - log ((2^s * (N / 2^s) : ℕ):ℝ)) / log 2 := by
    simp only [Real.logb, Nat.cast_mul, Nat.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    field_simp
    <;> ring
  rw [he]
  refine ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hl)) h2.le, ?_⟩
  calc
    _ ≤ (q:ℝ) * (2 / R^20) / log 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu.trans hb) (by positivity)) h2.le
    _ = _ := by ring
end Q484.MovingCompare
