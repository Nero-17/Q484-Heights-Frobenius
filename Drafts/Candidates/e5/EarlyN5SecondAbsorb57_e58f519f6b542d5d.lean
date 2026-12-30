import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5SecondAbsorb57 (C lossExponent : ℝ) (hc : 0 < C) :
    ∃ T : ℝ, C + 1 < T ∧ lossExponent + 1 < T ∧
      ∀ (R P : ℝ), 2 ≤ R → 1 ≤ P →
      ∀ {I : Type} [Fintype I] (original changed : I → ℂ)
        (distance perturbation displacement : ℝ),
      distance ≤ (2 : ℝ) ^ (-(P * R ^ T)) →
      perturbation ≤ (2 : ℝ) ^ (-(P * R ^ T)) →
      displacement ≤ distance + perturbation →
      Real.sqrt (∑ i, ‖changed i - original i‖ ^ 2) ≤
        (displacement + (2 : ℝ) ^ (-(P * R ^ T))) * (2 : ℝ) ^ (P * R ^ lossExponent) →
      Real.sqrt (∑ i, ‖changed i - original i‖ ^ 2) ≤ (2 : ℝ) ^ (-(P * R ^ C)) := by
  let M := max C lossExponent
  have hC : C ≤ M := le_max_left _ _
  have hL : lossExponent ≤ M := le_max_right _ _
  refine ⟨M + 2, by linarith, by linarith, ?_⟩
  intro R P hR hP I inst original changed distance perturbation displacement hd hp hu he
  have hr : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hm : 1 ≤ R ^ M := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hr (show (0 : ℝ) ≤ M by linarith)
  have hb : 1 ≤ P * R ^ M := one_le_mul_of_one_le_of_one_le hP hm
  have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hC) hP0
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hL) hP0
  have h3 : 4 * (P * R ^ M) ≤ P * R ^ (M + 2) := by
    rw [Real.rpow_add h0, Real.rpow_two, ← mul_assoc P (R ^ M) (R ^ 2), mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith : (4 : ℝ) ≤ R ^ 2) (zero_le_one.trans hb)
  refine he.trans ?_
  calc
    _ ≤ (2 : ℝ) ^ (2 : ℝ) * 2 ^ (-(P * R ^ (M + 2))) * 2 ^ (P * R ^ lossExponent) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Real.rpow_two]
      have hpos : 0 < (2 : ℝ) ^ (-(P * R ^ (M + 2))) := by positivity
      linarith
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Q484.Unnumbered20
