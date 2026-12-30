import Q484.Height.Grid

namespace Q484.Crystal

theorem n22LongModelRow (n x X c C err : ℝ) (coord : Fin 3 → ℝ)
    (hn : 0 < n) (hu : n ≤ 1) (hc : 0 ≤ C)
    (disk : x ≤ 1 ∨ ∃ s : ℝ, 0 < s ∧ n * s ≤ s ^ 2 ∧ x = (s⁻¹) ^ 2)
    (translate : X ≤ max x c)
    (row : ∀ j, coord j ≤ err + C * (Real.log (n⁻¹) + Real.log (max 1 X) / 2)) :
    ∀ j, coord j ≤ err + (C / 2) * Real.log (max 1 c) + (2 * C) * Real.log (n⁻¹) := by
  have h1 : 1 ≤ n⁻¹ := by simpa only [one_div, inv_one] using one_div_le_one_div_of_le hn hu
  have h2 : 1 ≤ (n⁻¹) ^ 2 := one_le_pow₀ h1
  have hx : x ≤ (n⁻¹) ^ 2 := by
    rcases disk with h | ⟨s, hs, he, rfl⟩
    · exact h.trans h2
    have hns : n ≤ s := by
      by_contra! h
      exact hs.ne' (Q484.Height.grid_parameter_zero hs.le h he)
    have hi : s⁻¹ ≤ n⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hn hns
    exact pow_le_pow_left₀ (by positivity) hi 2
  have hleft : (n⁻¹) ^ 2 ≤ (n⁻¹) ^ 2 * max 1 c :=
    le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have hright : max 1 c ≤ (n⁻¹) ^ 2 * max 1 c :=
    le_mul_of_one_le_left (le_trans zero_le_one (le_max_left _ _)) h2
  have hX : max 1 X ≤ (n⁻¹) ^ 2 * max 1 c :=
    max_le (h2.trans hleft) (translate.trans (max_le (hx.trans hleft)
      ((le_max_right _ _).trans hright)))
  have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hX
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hl
  intro j
  apply (row j).trans
  linarith [mul_le_mul_of_nonneg_left hl hc]

end Q484.Crystal
