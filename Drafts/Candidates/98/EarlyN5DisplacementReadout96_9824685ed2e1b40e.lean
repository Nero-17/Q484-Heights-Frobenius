import EarlyN5Perturbation58
import EarlyN5SecondAbsorb57

namespace Q484.Unnumbered20

theorem earlyN5DisplacementReadout96 (C a : ℝ) (hc : 0 < C) :
    ∃ T : ℝ, C + 1 < T ∧ a + 1 < T ∧
      ∀ (R P : ℝ), 2 ≤ R → 1 ≤ P →
      ∀ (m w b : ℕ), 2 ≤ m → (w : ℝ) * Real.sqrt b ≤ m →
      P * R ^ T ≤ (m : ℝ)^3 →
      ∀ {I : Type} [Fintype I] (original changed : I → ℂ)
        (distance displacement cost : ℝ),
      distance ≤ (2 : ℝ)^(-(P * R ^ T)) →
      displacement ≤ distance + (w : ℝ) * Real.sqrt b * m * (2 : ℝ)^(-(2 * (m : ℝ)^3)) →
      0 ≤ displacement →
      cost ≤ (2 : ℝ)^(P * R ^ a) →
      (displacement ≤ 1 → Real.sqrt (∑ i, ‖original i - changed i‖ ^ 2) ≤
        cost * (displacement + (2 : ℝ)^(-(P * R ^ T)))) →
      displacement ≤ 1 ∧ Real.sqrt (∑ i, ‖original i - changed i‖ ^ 2) ≤
        (2 : ℝ)^(-(P * R ^ C)) := by
  obtain ⟨T,hT,ha,absorb⟩ := earlyN5SecondAbsorb57 C a hc
  refine ⟨T,hT,ha,?_⟩
  intro R P hr hp m w b hm hw hs I inst original changed distance displacement cost hd hu hd0 hl readout
  have hpert := earlyN5Perturbation58 m w b hm hw P R T hs
  have hpow : 1 ≤ P * R ^ T :=
    one_le_mul_of_one_le_of_one_le hp (by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ R) (by linarith : (0 : ℝ) ≤ T))
  have he : (2 : ℝ)^(-(P * R ^ T)) ≤ 1/2 := by
    calc
      _ ≤ (2 : ℝ)^(-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hpow)
      _ = _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one, one_div]
  have hunit : displacement ≤ 1 := by linarith
  refine ⟨hunit, absorb R P hr hp changed original distance _ displacement hd hpert hu ?_⟩
  exact (readout hunit).trans ((mul_le_mul_of_nonneg_right hl
    (show 0 ≤ displacement + (2 : ℝ)^(-(P * R ^ T)) by positivity)).trans_eq (mul_comm _ _))

end Q484.Unnumbered20
