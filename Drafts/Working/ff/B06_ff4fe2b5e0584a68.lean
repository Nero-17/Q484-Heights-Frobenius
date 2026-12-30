import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  dsimp only
  have hd : 0 < (2:ℕ)^s := by positivity
  have hp : 0 < R := by linarith
  have hdN : (2:ℕ)^s ≤ N := by
    have hh := one_le_pow₀ hr (n := 20)
    exact_mod_cast (le_trans (le_mul_of_one_le_right (by positivity) hh) hgrid)
  have hn := lt_of_lt_of_le hd hdN
  have hm := Nat.div_pos hdN hd
  have hmn := Nat.mul_div_le N ((2:ℕ)^s)
  have hlt : N < 2^s * (N / 2^s + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hgrid2 : R^20 ≤ 2 * ((N / 2^s : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^s)
    apply le_trans hgrid
    have hb : N ≤ 2^s * (2 * (N / 2^s)) :=
      le_trans hlt.le (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hb
  have hl := retentionLossBound hd hm hmn
  have hz := Real.log_le_log (show (0:ℝ) < ↑((2:ℕ)^s * (N / 2^s)) by positivity)
    (show (((2:ℕ)^s * (N / 2^s) : ℕ) : ℝ) ≤ N by exact_mod_cast hmn)
  have hl2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hu : 1 / ((N / 2^s : ℕ) : ℝ) ≤ 2 / R^20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hgrid2
  refine ⟨by positivity, ?_⟩
  have he : logb 2 ((H*N^q : ℕ) : ℝ) -
      ((q:ℝ)*s + logb 2 ((H*(N / 2^s)^q : ℕ) : ℝ)) =
      (q:ℝ) * (log N - log (((2:ℕ)^s * (N / 2^s) : ℕ) : ℝ)) / log 2 := by
    unfold Real.logb
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    field_simp
    <;> ring
  rw [he]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hz)) hl2.le
  · calc
      _ ≤ (q:ℝ) * (2 / R^20) / log 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hl.trans hu) (by positivity)) hl2.le
      _ = _ := by ring

end Q484.MovingCompare
