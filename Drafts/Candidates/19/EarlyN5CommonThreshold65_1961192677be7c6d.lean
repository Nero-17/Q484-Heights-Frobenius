import Q484.Scales.Absorption

namespace Q484.Scales
open Filter

theorem earlyN5CommonThreshold65 {m D : ℕ → ℕ} (h : PaperScale m D)
    (k w b : ℕ) (α a T : ℝ) (hα : 0 < α) :
    ∀ᶠ i in atTop, 2 ≤ m i ∧ (w : ℝ) * Real.sqrt b ≤ m i ∧
      2 ≤ smoothR (m i) ∧ 1 ≤ precision α (m i) (D i) ∧
      (m i : ℝ) * smoothR (m i) ^ (a + 2) + 2 ≤ precision α (m i) (D i) ∧
      precision α (m i) (D i) * smoothR (m i) ≤ (m i : ℝ)^3 ∧
      precision α (m i) (D i) * smoothR (m i) ^ T ≤ (m i : ℝ)^3 := by
  have ha : 0 < 2 * α := by positivity
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 2),
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually
      (eventually_ge_atTop ((w : ℝ) * Real.sqrt b)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    h.absorb k 2 0 (a + 2) ha, h.threshold ha 4,
    h.precision_square α 1, h.precision_square α T] with i hm hw hr hs hd h1 ht
  have hm' : (2 : ℝ) ≤ m i := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m i := by linarith
  have hd' : (4 : ℝ) ≤ (D i : ℝ) ^ (2 * α) := hd
  have hp : 4 ≤ precision α (m i) (D i) := by
    unfold precision
    exact hd'.trans (le_mul_of_one_le_left (by positivity) hm1)
  have hs' : 2 * smoothR (m i) ^ (a + 2) ≤ (D i : ℝ) ^ (2 * α) := by
    simpa only [Real.rpow_zero, mul_one] using hs
  have hb := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) (m i))
  have hx : (m i : ℝ)^2 ≤ (m i : ℝ)^3 := pow_le_pow_right₀ hm1 (by decide)
  rw [Real.rpow_one] at h1
  refine ⟨hm, hw, hr, by linarith, ?_, h1.trans hx, ht.trans hx⟩
  unfold precision at hp ⊢
  linarith

end Q484.Scales
