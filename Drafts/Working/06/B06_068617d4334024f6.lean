import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  let D := 2^s
  let M := N / D
  have hd : 0 < D := by unfold D; positivity
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have hr' : 1 ≤ R^20 := one_le_pow₀ hr
  have hdn : D ≤ N := by
    have hh : (D : ℝ) * R^20 ≤ N := by simpa [D] using hgrid
    exact_mod_cast (show (D : ℝ) ≤ N by nlinarith)
  have hm : 0 < M := Nat.div_pos hdn hd
  have hn : 0 < N := lt_of_lt_of_le hd hdn
  have hl := Nat.mul_div_le N D
  have hdm : D * M ≤ N := hl
  have hu : N < D * (M + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div N D
    have ht := Nat.mod_lt N hd
    unfold M
    omega
  have hu' : (N : ℝ) < (D : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hu
  have hgr : (D : ℝ) * R^20 ≤ N := by simpa [D] using hgrid
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hbound : R^20 ≤ 2*(M:ℝ) := by
    have := lt_of_mul_lt_mul_left (lt_of_le_of_lt hgr hu') hd'.le
    linarith
  have hpos : 0 < log 2 := log_pos (by norm_num)
  have hlow := log_le_log (show 0 < ((D*M : ℕ):ℝ) by positivity) (show ((D*M : ℕ):ℝ) ≤ N by exact_mod_cast hdm)
  have hhigh := retentionLossBound hd hm hdm
  have hrec : 1 / (M:ℝ) ≤ 2 / R^20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  dsimp only
  refine ⟨Nat.mul_pos hH (Nat.pow_pos hm), ?_⟩
  change 0 ≤ logb 2 ((H*N^q : ℕ):ℝ) - ((q:ℝ)*s + logb 2 ((H*M^q : ℕ):ℝ)) ∧ _
  have he : logb 2 ((H*N^q : ℕ):ℝ) - ((q:ℝ)*s + logb 2 ((H*M^q : ℕ):ℝ)) =
      (q:ℝ) * (log N - log ((D*M : ℕ):ℝ)) / log 2 := by
    simp only [logb, Nat.cast_mul, Nat.cast_pow, D, Nat.cast_ofNat]
    rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity), log_pow]
    field_simp
    <;> ring
  change 0 ≤ _ ∧ logb 2 ((H*N^q : ℕ):ℝ) - ((q:ℝ)*s + logb 2 ((H*M^q : ℕ):ℝ)) ≤ _
  rw [he]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlow)) hpos.le
  · calc
      _ ≤ (q:ℝ) * (2/R^20) / log 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hhigh.trans hrec) (by positivity)) hpos.le
      _ = _ := by ring
end Q484.MovingCompare
