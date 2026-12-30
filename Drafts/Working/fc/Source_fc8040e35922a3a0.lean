import Q484.Smooth.RetentionBudget

namespace Q484.MovingCompare
open Q484.Smooth Real

theorem bench15_B06 (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  let d : ℕ := 2^s
  let m := N / d
  have hd : 0 < d := by unfold d; positivity
  have hrp : 1 ≤ R^20 := one_le_pow₀ hr
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hg : (d : ℝ) * R^20 ≤ N := by simpa [d] using hgrid
  have hdn : d ≤ N := by
    exact_mod_cast (show (d : ℝ) ≤ N by nlinarith)
  have hm : 0 < m := Nat.div_pos hdn hd
  have hmn : d * m ≤ N := Nat.mul_div_le N d
  have hlt : N < d * (m + 1) := by
    have hmod := Nat.mod_lt N hd
    have hdiv := Nat.mod_add_div N d
    unfold m
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hltR : (N : ℝ) < d * ((m : ℝ) + 1) := by exact_mod_cast hlt
  have hmr : R^20 ≤ 2 * (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 := lt_of_mul_lt_mul_left (hg.trans_lt hltR) hdR.le
    linarith
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < N := by exact_mod_cast (hd.trans_le hdn)
  have hhr : (0 : ℝ) < H := by exact_mod_cast hH
  have hl := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hlow : 0 ≤ log (N : ℝ) - log ((d*m : ℕ) : ℝ) :=
    sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast hmn))
  have hupp := retentionLossBound hd hm hmn
  have hbound : log (N : ℝ) - log ((d*m : ℕ) : ℝ) ≤ 2 / R^20 :=
    hupp.trans ((div_le_div_iff₀ hp (by linarith : 0 < R^20)).mpr (by linarith))
  change 0 < H * m^q ∧ _
  refine ⟨Nat.mul_pos hH (pow_pos hm q), ?_⟩
  have he : logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 ((H*m^q : ℕ) : ℝ)) =
      (q : ℝ) * (log (N : ℝ) - log ((d*m : ℕ) : ℝ)) / log 2 := by
    unfold logb
    push_cast
    rw [log_mul hhr.ne' (pow_pos hn q).ne', log_mul hhr.ne' (pow_pos hp q).ne',
      log_mul hdR.ne' hp.ne', log_pow, log_pow]
    have hdlog : log (d : ℝ) = s * log 2 := by simp [d, log_pow]
    rw [hdlog]
    field_simp
    <;> ring
  change 0 ≤ logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 ((H*m^q : ℕ) : ℝ)) ∧
    logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 ((H*m^q : ℕ) : ℝ)) ≤ _
  rw [he]
  refine ⟨div_nonneg (mul_nonneg (by positivity) hlow) hl.le, ?_⟩
  calc
    _ ≤ (q : ℝ) * (2 / R^20) / log 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) hl.le
    _ = _ := by ring
  
end Q484.MovingCompare
