import Q484.HeightGrid.SeriesBudget

namespace Q484.HeightGrid

theorem entry75JinShiftBudget (p : ℕ) [hp : Fact p.Prime]
    (P recvHeight : ℝ) (hP : 0 ≤ P) :
    let cut := seriesCutOrder 2 (max P recvHeight)
    let δ := (((p : ℝ)^2)⁻¹)^(cut+1)
    0 ≤ δ ∧ (2 : ℝ)^recvHeight * δ ≤ (2 : ℝ)^(-40 * P) := by
  dsimp only
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hr : ((p : ℝ)^2)⁻¹ ≤ (2 : ℝ)^(-(2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (2 : ℝ)^(2 : ℝ) = (2 : ℝ)^(2 : ℕ) by norm_num]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  refine ⟨by positivity, ?_⟩
  refine (seriesCutBudget (by norm_num : (0 : ℝ) < 2)
    (hP.trans (le_max_left P recvHeight)) (le_max_right P recvHeight)
    (by positivity : 0 ≤ ((p : ℝ)^2)⁻¹) hr).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (mul_le_mul_of_nonpos_left (le_max_left P recvHeight) (by norm_num))

end Q484.HeightGrid
