import Q484.Charts25.Character

open Filter

theorem Q484.ChartFull.atlasN6CutoffThreshold (a Lip : ℝ) :
    ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop, 2 ≤ R j ∧ 0 < (R j ^ b)⁻¹ ∧ 2 * (R j ^ b)⁻¹ ≤ 1 ∧
        1 ≤ (M j : ℝ) ∧ a * Lip ≤ (M j : ℝ) * (R j ^ b)⁻¹ := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with b hb
  intro R M hR hM
  filter_upwards [hR.eventually (eventually_ge_atTop (2 : ℝ)),
    hM.eventually (eventually_ge_atTop (max 1 (a * Lip)))] with j hj hbudget
  have hp : 2 ≤ R j ^ b := by
    exact hj.trans (by simpa using pow_le_pow_right₀ (show 1 ≤ R j by linarith) hb)
  have hpos : 0 < R j ^ b := by linarith
  have hsmall : 2 * (R j ^ b)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, one_mul]
    exact hp
  have hlow : 1 ≤ (M j : ℝ) * (R j ^ b)⁻¹ := (le_max_left _ _).trans hbudget
  refine ⟨hj, inv_pos.mpr hpos, hsmall, ?_, (le_max_right _ _).trans hbudget⟩
  exact hlow.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
