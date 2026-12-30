import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  dsimp only
  have hp : (0:ℝ) < 2^s := by positivity
  have hr20 : 1 ≤ R^20 := one_le_pow₀ hr
  have hn : 2^s ≤ N := by
    exact_mod_cast (show (2:ℝ)^s ≤ N from le_trans (le_mul_of_one_le_right hp.le hr20) hgrid)
  have hm : 0 < N / 2^s := Nat.div_pos hn (by positivity)
  have hn0 : 0 < N := lt_of_lt_of_le (by positivity) hn
  refine ⟨by positivity, ?_⟩
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hlow : (2:ℝ)^s * (↑(N / 2^s : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N (2^s)
  have hupp : (N:ℝ) < (2:ℝ)^s * ((↑(N / 2^s : ℕ) : ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ N (show 0 < 2^s by positivity))
  have hhalf : R^20 ≤ 2 * (↑(N / 2^s : ℕ) : ℝ) := by
    have hm1 : (1:ℝ) ≤ (↑(N / 2^s : ℕ) : ℝ) := by exact_mod_cast hm
    apply le_of_mul_le_mul_left _ hp
    exact hgrid.trans (hupp.le.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le))
  have ha := log_le_log (by positivity) hlow
  have hb := log_le_sub_one_of_pos (show 0 < (N:ℝ) / ((2:ℝ)^s * (↑(N / 2^s : ℕ) : ℝ)) by positivity)
  have hratio : (N:ℝ) / ((2:ℝ)^s * (↑(N / 2^s : ℕ) : ℝ)) ≤ 1 + 2 / R^20 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := (div_le_div_iff₀ (by positivity : 0 < (↑(N / 2^s : ℕ) : ℝ)) (by linarith : 0 < R^20)).mpr (show 1 * R^20 ≤ 2 * (↑(N / 2^s : ℕ) : ℝ) by linarith)
    have hh2 := (div_le_iff₀ (by positivity)).mp hh
    exact hupp.le.trans (by nlinarith [mul_le_mul_of_nonneg_left hh2 hp.le])
  rw [log_div (by positivity) (by positivity)] at hb
  have hmain := hb.trans (show (N:ℝ) / ((2:ℝ)^s * (↑(N / 2^s : ℕ) : ℝ)) - 1 ≤ 2 / R^20 by linarith)
  rw [log_mul (by positivity) (by positivity), log_pow] at ha hmain
  unfold logb
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity), log_pow]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) q)]
  · have hh := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg (α := ℝ) q)
    have hr0 : 0 < R := by linarith
    field_simp at hh ⊢
    linarith

end Q484.MovingCompare
