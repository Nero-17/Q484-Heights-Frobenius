import Q484.Scales.Paper
import Q484.MovingCompare.Spaces

open Filter Q484.Scales Q484.MovingCompare
theorem Q484.Mixed.u10PhysicalReceiveLimit :
open Filter Q484.Scales Q484.MovingCompare in
∀ {M D : ℕ → ℕ} (scale : PaperScale M D) (d k : ℕ) (hd : 0 < d) (u : ℝ),
  ∀ᶠ r in atTop,
    let R := smoothR (M r)
    let H := (M r : ℝ) * R ^ u
    let P := precision (exponent d (k+1)) (M r) (D r)
    0 ≤ H ∧ H ≤ P ∧
    ∀ b₀ : ℝ, 1 ≤ b₀ →
      let limit := P * R ^ (b₀-1)
      H ≤ limit ∧ min limit H = H ∧ H * Real.log 2 ≤ limit ∧
      ∀ x : ℝ, x ≤ (2:ℝ) ^ (min limit H) → x ≤ (2:ℝ)^H ∧ x ≤ (2:ℝ)^limit := by
  intro M D scale d k hd u
  have ha : 0 < 2 * exponent d (k+1) := by
    unfold exponent
    positivity
  filter_upwards [(scale.R_D u ha).def zero_lt_one,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with r small hr
  intro R H P
  have hR : 1 ≤ R := hr
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hpow : R ^ u ≤ (D r : ℝ) ^ (2 * exponent d (k+1)) := by
    change ‖R ^ u‖ ≤ (1:ℝ) * ‖(D r : ℝ) ^ (2 * exponent d (k+1))‖ at small
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hR₀ _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (D r)) _)] at small
    exact small
  have hH : 0 ≤ H := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hR₀ _)
  have hP : H ≤ P := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  refine ⟨hH, hP, ?_⟩
  intro b₀ hb limit
  have hlim : H ≤ limit := hP.trans (le_mul_of_one_le_right (hH.trans hP)
    (Real.one_le_rpow hR (sub_nonneg.mpr hb)))
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine ⟨hlim, min_eq_right hlim, (mul_le_of_le_one_right hH hlog).trans hlim, ?_⟩
  intro x hx
  rw [min_eq_right hlim] at hx
  exact ⟨hx, hx.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlim)⟩
