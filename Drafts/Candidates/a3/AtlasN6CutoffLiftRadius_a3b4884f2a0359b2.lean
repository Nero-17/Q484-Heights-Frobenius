import Mathlib
open Filter Topology Metric
open scoped NNReal

theorem Q484.Arch.atlasN6CutoffLiftRadius {g n : ℕ}
    (l : (Fin g → ℂ) → Fin n → ℂ) (hl : l 0 = 0)
    (L : ℝ≥0) (S : Set (Fin g → ℂ)) (hS : S ∈ 𝓝 0) (hlip : LipschitzOnWith L l S)
    (project : (Fin n → ℂ) → Fin g → ℂ) (hr : ∀ y ∈ S, project (l y) = y)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, 1 ≤ (M : ℝ) →
      ∀ y ∈ closedBall (0 : Fin g → ℂ) (δ / (M : ℝ)),
        y ∈ S ∧ project (l y) = y ∧
          ∀ z : Fin n → ℂ, z + l y ∈ closedBall z (a / (M : ℝ)) := by
  obtain ⟨r,hrpos,hs⟩ := nhds_basis_closedBall.mem_iff.mp hS
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  let δ := min r (a / ((L : ℝ) + 1))
  have hd : 0 < δ := lt_min hrpos (div_pos ha hpos)
  refine ⟨δ,hd,?_⟩
  intro M hM y hy
  have hm := zero_lt_one.trans_le hM
  have hyS : y ∈ S := hs (closedBall_subset_closedBall
    ((div_le_self hd.le hM).trans (min_le_left _ _)) hy)
  refine ⟨hyS,hr y hyS,?_⟩
  intro z
  have hbound : (L : ℝ) * δ ≤ a := by
    have h := (le_div_iff₀ hpos).mp (show δ ≤ a / ((L : ℝ) + 1) from min_le_right _ _)
    nlinarith only [h,hd]
  have hdistance := hlip.dist_le_mul y hyS 0 (mem_of_mem_nhds hS)
  rw [hl, dist_zero_right] at hdistance
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact hdistance.trans ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) L.coe_nonneg).trans
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hbound hm.le))
