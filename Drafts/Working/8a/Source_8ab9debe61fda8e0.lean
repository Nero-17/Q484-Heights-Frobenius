import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by

  let D : ℕ := 2^s
  let M := ⌊R^20⌋₊
  have hd : 0 < D := by unfold D; positivity
  have hr20 : 1 ≤ R^20 := one_le_pow₀ hr
  have hm : 0 < M := Nat.floor_pos.mpr hr20
  have hdm : D*M ≤ N := by
    have h : (D:ℝ) * M ≤ (N:ℝ) := by
      apply le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ R^20 by linarith)) (Nat.cast_nonneg D))
      simpa [D] using hgrid
    exact_mod_cast h
  have hn : 0 < N := lt_of_lt_of_le (Nat.mul_pos hd hm) hdm
  have ht : 0 < N/D := Nat.div_pos (le_trans (Nat.le_mul_of_pos_right D hm) hdm) hd
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hfloor : R^20 ≤ 2*(M:ℝ) := by
    have h : R^20 < (M:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hu := retentionLossBound hd hm hdm
  have hl := log_le_log (show (0:ℝ) < ((D*(N/D):ℕ):ℝ) by positivity)
    (show ((D*(N/D):ℕ):ℝ) ≤ (N:ℝ) by exact_mod_cast Nat.mul_div_le N D)
  have hb : 0 < log 2 := log_pos (by norm_num)
  have hloss : logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 ((H*(N/D)^q : ℕ):ℝ)) =
      (q:ℝ) * (log (N:ℝ) - log ((D*(N/D):ℕ):ℝ)) / log 2 := by
    unfold logb
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow]
    have hD : log (D:ℝ) = (s:ℝ)*log 2 := by simp [D, log_pow]
    rw [hD]
    field_simp
    <;> ring
  dsimp only
  change 0 < H*(N/D)^q ∧ _
  refine ⟨by positivity, ?_⟩
  rw [hloss]
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr hl)) hb.le, ?_⟩
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ hb.le
  calc
    _ ≤ (q:ℝ) * (1 / (M:ℝ)) := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg q)
    _ ≤ 2*(q:ℝ)/R^20 := by
      have hp : 0 < R^20 := by linarith
      have hmp : (0:ℝ) < M := by positivity
      field_simp
      <;> nlinarith [mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg q)]

end Q484.MovingCompare
