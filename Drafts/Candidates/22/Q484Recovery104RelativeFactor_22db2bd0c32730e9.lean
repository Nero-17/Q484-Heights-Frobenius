import Q484.Smooth.Relative

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 1500000

theorem recovery104RelativeFactor (N s m H : ℕ) [Nonempty (sliceData H m N s)] :
    let reference := Real.sqrt (∑ p, ‖exactTest N s m H p‖ ^ 2)
    let factor := (2 : ℝ)^(m*s) * Real.sqrt (Fintype.card (sliceData H m N s) : ℝ)
    0 < reference ∧
    reference ^ 2 = (Fintype.card (sliceEndpoint H m N s) : ℝ) ∧
    ∀ cost target : ℝ, 0 ≤ cost → factor * cost ≤ target →
      (Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) : ℝ) *
        cost ^ 2 ≤ (target * reference) ^ 2 := by
  intro reference factor
  have mass : ∑ p, ‖exactTest N s m H p‖ ^ 2 =
      (Fintype.card (sliceEndpoint H m N s) : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ w : sliceWords m s, ∑ p : sliceEndpoint H m N s,
          ‖(if w = p.2 then (1 : ℂ) else 0)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_eq_single p]
        · simp [exactTest]
        · intro q _ hq
          simp [exactTest, Ne.symm hq]
        · simp
      _ = _ := by
        rw [Finset.sum_comm]
        calc
          _ = ∑ _p : sliceEndpoint H m N s, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.sum_eq_single p.2]
            · simp
            · intro w _ hw
              simp [hw]
            · simp
          _ = _ := by simp
  have sqref : reference ^ 2 = (Fintype.card (sliceEndpoint H m N s) : ℝ) := by
    unfold reference
    rw [mass, Real.sq_sqrt (by positivity)]
  refine ⟨lt_of_lt_of_le zero_lt_one (exactTest_norm_ge_one N s m H), sqref, ?_⟩
  intro cost target hcost hb
  have hwords : (Fintype.card (sliceWords m s) : ℝ) = (2 : ℝ)^(m*s) := by
    simp [sliceWords, Fintype.card_fun]
  have hs : factor ^ 2 = ((2 : ℝ)^(m*s)) ^ 2 *
      (Fintype.card (sliceData H m N s) : ℝ) := by
    unfold factor
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpos : 0 ≤ factor * cost := by unfold factor; positivity
  calc
    _ = (factor * cost) ^ 2 * reference ^ 2 := by
      rw [mul_pow, hs, sqref]
      simp only [Fintype.card_prod, Nat.cast_mul, hwords]
      simp only [sliceEndpoint, Fintype.card_prod, Nat.cast_mul, hwords]
      ring
    _ ≤ target ^ 2 * reference ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hb 2) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

end Q484.Compression
