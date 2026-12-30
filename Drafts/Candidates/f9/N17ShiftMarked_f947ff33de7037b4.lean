import Q484.HeightGrid.SeriesExclusion

namespace Q484.HeightGrid

theorem entry75JinShiftMarked (p : ℕ) [hp : Fact p.Prime]
    (height b : ℝ) (t : ℕ) (hb : 0 ≤ b) :
    let cut := seriesCutOrder 2 (markedPrecision height b t)
    let δ := (((p : ℝ)^2)⁻¹)^(cut+1)
    0 ≤ δ ∧ (2 : ℝ)^b * δ ≤ (2 : ℝ)^(-40 * markedPrecision height b t) ∧
      ∀ weight : ℝ, weight ≤ (2 : ℝ)^b →
        weight * δ ≤ (2 : ℝ)^(-40 * markedPrecision height b t) := by
  intro cut δ
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hprec : b ≤ markedPrecision height b t := le_max_left _ _
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hr : ((p : ℝ)^2)⁻¹ ≤ (2 : ℝ)^(-(2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have htwo : (2 : ℝ)^(2 : ℝ) = (2 : ℝ)^(2 : ℕ) := by
      simpa using Real.rpow_natCast (2 : ℝ) 2
    rw [htwo, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hprice : (2 : ℝ)^b * δ ≤ (2 : ℝ)^(-40 * markedPrecision height b t) :=
    seriesCutBudget (by norm_num : (0 : ℝ) < 2) (hb.trans hprec) hprec
      (by positivity : 0 ≤ ((p : ℝ)^2)⁻¹) hr
  exact ⟨hδ, hprice, fun _ hw => (mul_le_mul_of_nonneg_right hw hδ).trans hprice⟩

end Q484.HeightGrid
