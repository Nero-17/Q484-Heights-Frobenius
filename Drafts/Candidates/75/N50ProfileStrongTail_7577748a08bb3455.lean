import Q484.MovingCompare.CostProfile

namespace Q484.Unnumbered

theorem n50ProfileStrongTail : (∀ {U W P threshold : ℝ} {q precision : ℕ}, Q484.MovingCompare.CostProfile U W q P threshold → 40 ≤ U → (precision : ℝ) ≤ W → (2 : ℝ)^(-(U^350)) * U^102 ≤ 1 ∧ (∀ f : ℝ, f ≤ (2 : ℝ)^(-(U^350)) → f * U^101 ≤ 1 / 12) ∧ 4 * (precision : ℝ) * U^101 ≤ (q : ℝ)) := by
  intro U W P threshold q precision cost hu hprec
  have hU : 0 ≤ U := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : 1 ≤ 3 / Real.log 2 := by
    apply (le_div_iff₀ hlog).mpr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have htol : 0 ≤ (2 : ℝ)^(-(U^350)) := by positivity
  have hstrong : (2 : ℝ)^(-(U^350)) * U^102 ≤ 1 := by
    refine le_trans ?_ (cost.hfinal (U^102) le_rfl)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (le_mul_of_one_le_left htol hcoeff) (le_add_of_nonneg_right (by positivity))
  refine ⟨hstrong, ?_, ?_⟩
  · intro f hf
    have h := mul_le_mul_of_nonneg_right hf (show 0 ≤ U^101 by positivity)
    have h' : (2 : ℝ)^(-(U^350)) * U^101 * 12 ≤ 1 := by
      calc
        _ ≤ (2 : ℝ)^(-(U^350)) * U^101 * U :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 : ℝ)^(-(U^350)) * U^102 := by rw [mul_assoc, ← pow_succ]
        _ ≤ 1 := hstrong
    exact h.trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr h')
  · calc
      _ = (precision : ℝ) * (4 * U^101) := by ring
      _ ≤ (precision : ℝ) * (4 * U^102) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ U) (by norm_num)) (by norm_num)
      _ ≤ _ := cost.hbig precision hprec

end Q484.Unnumbered
