import Mathlib

namespace Q484.FT14LaurentBudget

theorem split : ∀ {I G : Type} [CommGroup G] (s : Finset I) (r : I → ℤ) (y : I → G),
    (∏ i ∈ s, y i ^ r i) =
      ∏ i ∈ s, y i ^ (r i).toNat * (y i)⁻¹ ^ (-r i).toNat ∧
    (∑ i ∈ s, ((r i).toNat + (-r i).toNat)) = ∑ i ∈ s, (r i).natAbs := by
  intro I G inst s r y
  constructor
  · apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
    congr 1
    omega
  · apply Finset.sum_congr rfl
    intro i _
    omega

theorem rows : ∀ {I R : Type} (s : Finset I) (r : I → ℤ) (y : R → I → ℝ)
    (b : I → ℝ), (∀ x i, i ∈ s → 0 < y x i) →
    (∀ x i, i ∈ s → max 0 (Real.log (max (y x i) (y x i)⁻¹)) ≤ b i) →
    ∀ x, |Real.log (∏ i ∈ s, y x i ^ r i)| ≤
      ∑ i ∈ s, (((r i).toNat : ℝ) + ((-r i).toNat : ℝ)) * b i := by
  intro I R s r y b hy hb x
  rw [Real.log_prod (fun i hi => zpow_ne_zero (r i) (hy x i hi).ne')]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have h : |Real.log (y x i)| ≤ b i := by
    have hm := (le_max_right _ _).trans (hb x i hi)
    apply abs_le.mpr
    constructor
    · have h' := (Real.log_le_log (inv_pos.mpr (hy x i hi))
        (le_max_right (y x i) (y x i)⁻¹)).trans hm
      rw [Real.log_inv] at h'
      exact neg_le.mp h'
    · exact (Real.log_le_log (hy x i hi) (le_max_left _ _)).trans hm
  have he : |(r i : ℝ)| = ((r i).toNat : ℝ) + ((-r i).toNat : ℝ) := by
    have hz : |r i| = ((r i).toNat : ℤ) + ((-r i).toNat : ℤ) := by
      rcases le_total 0 (r i) with hp | hn
      · rw [abs_of_nonneg hp]
        omega
      · rw [abs_of_nonpos hn]
        omega
    exact_mod_cast hz
  rw [Real.log_zpow, abs_mul, ← he]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end Q484.FT14LaurentBudget
