import Q484.SignedFull.ActualTailScale
import Q484.Scales.Absorption

open Q484.Scales Q484.ReceivingFull Filter
theorem Q484.ReceivingFull.u10FullTaylorDiscPrice :
open Q484.Scales Filter in
∀ {m D : ℕ → ℕ} (paper : PaperScale m D) {α : ℝ}, 0 < α →
  ∀ H δ c : ℝ, 0 < δ → δ ≤ 1 →
  ∀ᶠ i in atTop,
    let J := jetOrder (m i)
    let R := smoothR (m i)
    let scale := precision α (m i) (D i)
    ∀ bits d : ℕ, (bits : ℝ) ≤ m i * R^c → (d : ℝ) ≤ m i * R^c →
      ∀ k : ℕ, k ≤ J →
        (2 : ℝ)^bits * (max 1 H)^d / δ^k ≤ (2 : ℝ)^scale := by
  intro m D paper α ha H δ c hd hd1
  filter_upwards [actual_tail_scale paper (half_pos ha) H δ c hd hd1,
    paper.threshold ha 2, paper.D_top.eventually (eventually_gt_atTop 0)] with i h ht hD
  intro J R scale bits d hb hdg k hk
  have hpos : 0 < (D i : ℝ) := by exact_mod_cast hD
  have hprice : 2 * precision (α / 2) (m i) (D i) ≤ scale := by
    unfold scale precision
    rw [show 2 * (α / 2) = α by ring, show 2 * α = α + α by ring,
      Real.rpow_add hpos]
    calc
      _ = (m i : ℝ) * (2 * (D i : ℝ)^α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht (Real.rpow_pos_of_pos hpos _).le) (Nat.cast_nonneg _)
  have hcost := (h.2.2.2 bits d hb hdg).trans
    (mul_le_mul_of_nonneg_right hprice (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  have hrad := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k : ℝ) ≤ (J : ℝ))
    (Real.log_nonneg ((one_le_div hd).mpr hd1))
  have hH : 0 < max 1 H := zero_lt_one.trans_le (le_max_left _ _)
  rw [show (2:ℝ)^bits * (max 1 H)^d / δ^k =
      (2:ℝ)^bits * (max 1 H)^d * (1 / δ)^k by rw [div_pow,one_pow]; ring]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num)]
  exact (add_le_add le_rfl hrad).trans hcost
