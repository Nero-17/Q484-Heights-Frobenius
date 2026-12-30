import Q484.Quant.Reduction
import Q484.QuantFull.Endpoint
open Q484.Quant MvPolynomial

theorem Q484.Quant.n15BinaryEndpoint :
    ∀ {ι M : Type} [Fintype ι] [NormedField M] [CharZero M] [IsUltrametricDist M]
    (z : ι → M),
    (∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent (Fintype.card ι) r < E →
      ExactHeightMeasure z r E) →
    ∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent (Fintype.card ι) r < E →
    ∃ c : ℝ, 0 < c ∧ 0 < c * Real.log 2 ^ E + 1 ∧
      ∀ f : MvPolynomial ι ℤ, f ≠ 0 → f.totalDegree ≤ r →
      ∀ H : ℝ, 2 ≤ H → (∃ m, |(f.coeff m : ℝ)| = H) →
      (∀ m, |(f.coeff m : ℝ)| ≤ H) →
      0 < ‖eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ ∧
      -Real.log ‖eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ ≤
        (2 : ℝ) ^ (c * Real.log H ^ E) ∧
      -Real.logb 2 ‖eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ ≤
        (2 : ℝ) ^ ((c * Real.log 2 ^ E + 1) * Real.logb 2 H ^ E) := by
  intro ι M _ _ _ _ z family r hr E he
  have hE : 0 ≤ E := le_trans (by unfold criticalExponent; positivity) he.le
  obtain ⟨c, hc, bound⟩ := family r hr E he
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c, hc, by positivity, ?_⟩
  intro f hf hd H hH hm hcoeff
  obtain ⟨hn, hval⟩ := bound f hf hd H hH hm hcoeff
  refine ⟨hn, hval, ?_⟩
  have hb : 1 ≤ Real.logb 2 H := by
    rw [Real.logb, le_div_iff₀ hl, one_mul]
    exact Real.log_le_log (by norm_num) hH
  have hz : 1 ≤ Real.logb 2 H ^ E := Real.one_le_rpow hb hE
  have hprod : Real.log H ^ E = Real.log 2 ^ E * Real.logb 2 H ^ E := by
    rw [← Real.mul_rpow hl.le (zero_le_one.trans hb), Real.logb, mul_comm (Real.log 2), div_mul_cancel₀ _ hl.ne']
  conv_lhs => rw [Real.logb, ← neg_div]
  calc
    _ ≤ (2 : ℝ) ^ (c * Real.log H ^ E) / Real.log 2 := div_le_div_of_nonneg_right hval hl.le
    _ ≤ (2 : ℝ) ^ (c * Real.log H ^ E) * 2 := by
      rw [div_le_iff₀ hl, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by linarith [Real.log_two_gt_d9])
    _ = (2 : ℝ) ^ (c * Real.log H ^ E + 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      rw [hprod, add_mul, one_mul, mul_assoc]
      exact add_le_add le_rfl hz
