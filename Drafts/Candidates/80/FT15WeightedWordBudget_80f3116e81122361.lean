import FT15PathFourier
import FT15FourierBudget

namespace Q484.Tensor

theorem ft15WeightedWordBudget :
∀ {S I J F K : Type} [Fintype J] [CommSemiring F] [NormedField K]
    (w : List S) (p : S → I → I → MvPolynomial J F) (ρ : F →+* K)
    (t d k L₁ N T D : ℕ) (P M B coeffBits overhead loss : ℝ),
    0 < N → 1 ≤ M → 1 ≤ B →
    (∀ s ∈ w, ∀ i j, ∀ b ∈ (p s i j).support, (∑ a, b a) ≤ D) →
    (∀ s ∈ w, ∀ i j, ∀ b ∈ (p s i j).support,
      ‖ρ ((p s i j).coeff b)‖ ≤ (N : ℝ) ^ (d * k * L₁) * (T.factorial : ℝ) * (2 : ℝ) ^ coeffBits) →
    coeffBits + (D : ℝ) * (Real.log M / Real.log 2) ≤ overhead →
    (d : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T ≤ (loss - overhead) * Real.log 2 →
    loss + (w.length + (t : ℝ) * (w.length + 1)) * (Real.log B / Real.log 2) ≤ 29 * P →
    (∀ s ∈ w, ∀ i j, ∀ b ∈ (p s i j).support,
      ‖ρ ((p s i j).coeff b)‖ * M ^ (∑ a, b a) ≤ (2 : ℝ) ^ loss) ∧
    B ^ w.length * (B ^ (w.length + 1)) ^ t ≤ (2 : ℝ) ^ (29 * P - loss) := by
  intro S I J F K _ _ _ w p ρ t d k L₁ N T D P M B coeffBits overhead loss
    hN hM hB hdegree hcoeff hweight hf hp
  obtain ⟨hc, hpath⟩ := ft15PathFourier w t d k L₁ N T P B overhead loss hB hf hp
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcost : (2 : ℝ)^coeffBits * M^D ≤ (2 : ℝ)^overhead := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul_of_nonneg_right hweight htwo.le
    rw [add_mul, mul_assoc (D : ℝ), div_mul_cancel₀ _ htwo.ne'] at h
    exact h
  refine ⟨?_, hpath⟩
  intro s hs i j b hb
  refine (mul_le_mul (hcoeff s hs i j b hb)
    (pow_le_pow_right₀ hM (hdegree s hs i j b hb)) (by positivity) (by positivity)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hcost (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (ft15FourierCost d k L₁ N T hN)
      (by positivity : 0 ≤ (2 : ℝ)^overhead)).trans hc)

end Q484.Tensor
