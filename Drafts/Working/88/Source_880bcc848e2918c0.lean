import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  have hd : 0 < (2:ℕ)^s := by positivity
  have hR : 1 ≤ R^20 := one_le_pow₀ hr
  have hdn : (2:ℕ)^s ≤ N := by
    exact_mod_cast (show (2:ℝ)^s ≤ N from le_trans (le_mul_of_one_le_right (by positivity) hR) hgrid)
  have hm : 0 < N / (2:ℕ)^s := Nat.div_pos hdn hd
  have hn : 0 < N := by omega
  have hprod := Nat.mul_div_le N ((2:ℕ)^s)
  have hbound := retentionLossBound hd hm hprod
  have hnon := Real.log_le_log (by positivity : (0:ℝ) < ((2^s * (N / 2^s) : ℕ) : ℝ)) (by exact_mod_cast hprod : ((2^s * (N / 2^s) : ℕ) : ℝ) ≤ (N:ℝ))
  have hu : N < 2^s * (N / 2^s + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hms : R^20 ≤ 2 * ((N / 2^s : ℕ) : ℝ) := by
    have hcast : (N:ℝ) < (2:ℝ)^s * (((N / 2^s : ℕ) : ℝ) + 1) := by exact_mod_cast hu
    have hm1 : (1:ℝ) ≤ ((N / 2^s : ℕ) : ℝ) := by exact_mod_cast hm
    linarith [lt_of_mul_lt_mul_left (lt_of_le_of_lt hgrid hcast) (by positivity : (0:ℝ) ≤ 2^s)]
  have hfrac : 1 / ((N / 2^s : ℕ) : ℝ) ≤ 2 / R^20 := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  dsimp only
  refine ⟨by positivity, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.logb, Real.logb,
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hbound hnon
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hnon (Nat.cast_nonneg (α := ℝ) q)]
  · have hq := mul_le_mul_of_nonneg_left (hbound.trans hfrac) (Nat.cast_nonneg (α := ℝ) q)
    have hR0 : 0 < R := by linarith
    field_simp at hq ⊢
    nlinarith

end Q484.MovingCompare
