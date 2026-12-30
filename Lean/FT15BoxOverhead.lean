import FT15PathFourier

namespace Q484.Quant

theorem ft15BoxOverhead {X ι K : Type} [Fintype ι] [Field K]
    (L : List X) (t d k L₁ N T c : ℕ) (P B overhead loss H : ℝ)
    (Z : MvPolynomial ι K) (φ : K →+* ℂ)
    (hB : 1 ≤ B)
    (hbox : (∑ b ∈ Z.support, ‖φ ((MvPolynomial.C (c : K) * Z).coeff b)‖) ≤
      (c : ℝ) * (((k : ℝ) + 1) ^ Fintype.card ι * H ^ k))
    (hcost : ((c : ℝ) * (((k : ℝ) + 1) ^ Fintype.card ι * H ^ k)) ^ T ≤
      (2 : ℝ) ^ overhead)
    (hf : (d : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T ≤
      (loss - overhead) * Real.log 2)
    (hp : loss + (L.length + (t : ℝ) * (L.length + 1)) * (Real.log B / Real.log 2) ≤ 29 * P) :
    Real.exp ((d : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T) *
      (∑ b ∈ Z.support, ‖φ ((MvPolynomial.C (c : K) * Z).coeff b)‖) ^ T ≤
      (2 : ℝ) ^ loss ∧
    B ^ L.length * (B ^ (L.length + 1)) ^ t ≤ (2 : ℝ) ^ (29 * P - loss) := by
  obtain ⟨hfourier, hpath⟩ :=
    Q484.Tensor.ft15PathFourier L t d k L₁ N T P B overhead loss hB hf hp
  refine ⟨?_, hpath⟩
  exact (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hbox T).trans hcost)
    (Real.exp_pos _).le).trans hfourier

end Q484.Quant
