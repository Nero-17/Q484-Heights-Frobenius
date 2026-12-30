import Q484.HeightGrid.SeriesBudget

namespace Q484.HeightGrid

theorem entry75JinShiftFixed (p : ℕ) [hp : Fact p.Prime]
    (P recvHeight : ℝ) (hP : 0 ≤ P) (hrecv : recvHeight ≤ P)
    (cut : ℕ) (hcut : cut = seriesCutOrder 2 P) :
    seriesCutOrder 2 (max P recvHeight) = cut ∧
    (((p : ℝ)^2)⁻¹)^(seriesCutOrder 2 (max P recvHeight)+1) =
      (((p : ℝ)^2)⁻¹)^(cut+1) ∧
    0 ≤ (((p : ℝ)^2)⁻¹)^(cut+1) ∧
    (2 : ℝ)^recvHeight * (((p : ℝ)^2)⁻¹)^(cut+1) ≤ (2 : ℝ)^(-40 * P) := by
  rw [max_eq_left hrecv, hcut]
  refine ⟨rfl, rfl, by positivity, ?_⟩
  apply seriesCutBudget (by norm_num : (0 : ℝ) < 2) hP hrecv (by positivity)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (2 : ℝ)^(2 : ℝ) = (2 : ℝ)^(2 : ℕ) by norm_num]
  exact inv_anti₀ (by norm_num) (by nlinarith)

end Q484.HeightGrid
