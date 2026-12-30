import Q484.Local.GroupRankNormalized
import Q484.Smooth.IdealNorm
import Q484.Local.RegisterCost
open NumberField Q484.Smooth Q484.Local
set_option maxHeartbeats 2000000 in
theorem Q484.Local.n4GlobalSampleEnvelope :
∀ {K X Y L α : Type} [Field K] [NumberField K]
  (M : L → Matrix X Y K) (den : α → Ideal (NumberField.RingOfIntegers K))
  (r : Finset α) (n : ℕ) (a H : ℝ),
  (∀ b ∈ r, den b ≠ ⊥) →
  (∀ j x y, IdealClears ((∏ b ∈ r, den b) ^ n) (M j x y)) →
  (n : ℝ) * (∑ b ∈ r, normalizedLogNorm (den b)) / Real.log 2 + a ≤ H →
  ∃ f : FinitePlace K → ℝ, (∀ w, 0 ≤ f w) ∧
    (∀ (w : FinitePlace K) j x y, groupRankAbs w (M j x y) ≤ (2 : ℝ) ^ f w) ∧
    ∀ s : Finset (FinitePlace K),
      (∑ w ∈ s, groupRankDegree w / (Module.finrank ℚ K : ℝ) * f w) + a ≤ H := by
  classical
  intro K X Y L α _ _ M den r n a H hn hc hbudget
  have hne : (∏ b ∈ r, den b) ^ n ≠ ⊥ := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr hn)
  obtain ⟨f, hf, hbound, hcost⟩ := registerFiniteCost _ hne (fun _ => 0)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun w => f w / Real.log 2 / groupRankDegree w,
    fun w => div_nonneg (div_nonneg (hf w) hlog.le) (groupRankDegree_pos w).le, ?_, ?_⟩
  · intro w j x y
    apply (groupRankNorm_single w _ (groupRankDegree_pos w) (M j x y) _).mpr
    rw [div_mul_cancel₀ _ (groupRankDegree_pos w).ne',
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hlog.ne']
    exact hbound w _ (fun _ h => h) _ (hc j x y)
  · intro s
    have he := hcost s
    unfold coefficientCost at he
    rw [Finset.sum_empty, zero_add, normalizedLogNorm_prod_pow den r n hn] at he
    have hsum := le_of_add_le_add_right he
    apply le_trans _ hbudget
    apply add_le_add_left
    apply le_trans _ (div_le_div_of_nonneg_right hsum hlog.le)
    rw [Finset.sum_div]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro w _
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (groupRankDegree_pos w).ne']
    ring
