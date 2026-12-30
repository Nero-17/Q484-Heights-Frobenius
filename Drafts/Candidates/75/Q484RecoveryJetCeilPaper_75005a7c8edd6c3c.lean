import Q484.Scales.Paper
import Q484RecoveryJetCeil

namespace Q484.Smooth
open Filter Q484.Scales

theorem jetCeilPaper508 {m D : ℕ → ℕ} (h : PaperScale m D)
    (k d : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ i in atTop,
      let L := ⌈X (m i) ^ 3⌉₊
      let T := ⌈(m i : ℝ) * smoothR (m i) ^ 20⌉₊ + L ^ k * m i
      ((k * L * d * T : ℕ) : ℝ) / jetOrder (m i) ≤ (smoothR (m i) ^ 18)⁻¹ := by
  have hx : Tendsto (fun i => X (m i)) atTop atTop :=
    (Real.tendsto_logb_atTop (show (1 : ℝ) < 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp h.m_top)
  have small (a b : ℕ) (hb : 0 < b) :
      ∀ᶠ i in atTop, (auxU k (m i) : ℝ) ^ a ≤ smoothR (m i) ^ b := by
    filter_upwards [(h.U_R k (a : ℝ) (show (0 : ℝ) < (b : ℝ) by exact_mod_cast hb)).bound
      zero_lt_one] with i hi
    have hr := smoothR_pos (m i)
    simpa only [Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (auxU k (m i) : ℝ) ^ a by positivity),
      abs_of_nonneg (show 0 ≤ smoothR (m i) ^ b by positivity), one_mul] using hi
  filter_upwards [h.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    hx.eventually (eventually_ge_atTop 1),
    ((U_top (k := k) hk).comp h.m_top).eventually (eventually_ge_atTop (3*k*d)),
    small k 20 (by decide), small 2 2 (by decide)] with i hm hr hx' hc hcount hcost
  have hl : (⌈X (m i) ^ 3⌉₊ : ℝ) ≤ (auxU k (m i) : ℝ) := by
    apply Nat.cast_le.mpr
    exact Nat.ceil_mono (pow_le_pow_right₀ hx' (show 3 ≤ 10*k by omega))
  have hc' : (3 : ℝ) * k * d ≤ (auxU k (m i) : ℝ) := by
    change 3*k*d ≤ auxU k (m i) at hc
    exact_mod_cast hc
  apply jetCeilRatio508 k d (m i) (X (m i)) (smoothR (m i)) hm hr
  · exact (pow_le_pow_left₀ (by positivity) hl k).trans hcount
  · calc
      _ = (3 : ℝ) * k * d * ⌈X (m i) ^ 3⌉₊ := by ring
      _ ≤ (auxU k (m i) : ℝ) * auxU k (m i) :=
        mul_le_mul hc' hl (by positivity) (by positivity)
      _ ≤ _ := by simpa only [sq] using hcost

#print axioms jetCeilPaper508
end Q484.Smooth
