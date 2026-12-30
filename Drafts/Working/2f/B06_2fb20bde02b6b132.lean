import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  dsimp only
  have hrp : 1 ≤ R^20 := one_le_pow₀ hr
  have hd : 0 < (2:ℕ)^s := by positivity
  have hdn : (2:ℕ)^s ≤ N := by
    have : (2:ℝ)^s ≤ N := le_trans (le_mul_of_one_le_right (by positivity) hrp) hgrid
    exact_mod_cast this
  have hn := lt_of_lt_of_le hd hdn
  have hm : 0 < N / 2^s := Nat.div_pos hdn hd
  have hp : 0 < R^20 := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlow := log_le_log (show 0 < (((2:ℕ)^s * (N / 2^s) : ℕ) : ℝ) by positivity)
    (show (((2:ℕ)^s * (N / 2^s) : ℕ) : ℝ) ≤ (N:ℝ) by exact_mod_cast Nat.mul_div_le N (2^s))
  have hu := retentionLossBound hd hm (Nat.mul_div_le N (2^s))
  have hm' : R^20 ≤ 2 * ((N / 2^s : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^s by positivity)
    refine hgrid.trans ?_
    have hlt : N < 2^s * (N / 2^s + 1) := by
      have := Nat.mod_lt N hd
      have := Nat.mod_add_div N (2^s)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hh : N ≤ 2^s * (2 * (N / 2^s)) :=
      hlt.le.trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hh
  have hbound : 1 / ((N / 2^s : ℕ) : ℝ) ≤ 2 / R^20 := by
    rw [div_le_div_iff₀ (by positivity) hp]
    simpa using hm'
  have hub := hu.trans hbound
  push_cast at hlow hub
  rw [log_mul (by positivity) (by positivity), log_pow] at hlow hub
  refine ⟨by positivity, ?_⟩
  unfold Real.logb
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) q)]
  · have hb := (le_div_iff₀ hp).mp hub
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) q)]
end Q484.MovingCompare
