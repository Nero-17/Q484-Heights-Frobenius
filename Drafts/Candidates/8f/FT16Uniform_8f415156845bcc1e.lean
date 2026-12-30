import JMapHeightN16Forward
import JMapHeightN16Reverse

namespace Q484.QuantTheta
open Q484.Quant MvPolynomial

theorem ft16Uniform {ι M : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField M] [CharZero M] [IsUltrametricDist M] [IsAlgClosed M]
    (z : ι → M) (hz : AlgebraicIndependent ℚ z)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ x : ℤ, ‖(x : M)‖ = (padicNorm p (x : ℚ) : ℝ))
    {r d₀ : ℕ} (hr : 2 ≤ r) (hd : 0 < d₀) {E : ℝ}
    (he : criticalExponent (Fintype.card ι) (d₀ * r) < E) :
    (∃ A : ℝ, 0 < A ∧
      ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* M), Module.finrank ℚ K ≤ d₀ →
      ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H →
      (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d₀) →
      Module.finrank ℚ K * f.totalDegree ≤ d₀ * r ∧
      eval z (MvPolynomial.map σ f) ≠ 0 ∧
      -Real.log ‖eval z (MvPolynomial.map σ f)‖ ≤ (2 : ℝ) ^ (A * Real.log H ^ E)) ∨
    Nonempty (QuantitativeInput (d₀ * r)
      (stoppingDimension (Fintype.card ι) (d₀ * r)) E z) := by
  have hpos : 0 < d₀ * r := Nat.mul_pos hd (by omega)
  rcases integral_or_input z hz p hp hnorm hpos he with hi | pending
  · have hf : FieldMeasure z r d₀ E := (n16_forward (d := d₀) (r := r) hi he).1
    obtain ⟨A, hA, bound⟩ := n16Reverse hf
    refine Or.inl ⟨A, hA, ?_⟩
    intro K _ _ σ hK f H hne hdeg hH hc
    exact ⟨Nat.mul_le_mul hK hdeg, bound σ hK f H hne hdeg hH hc⟩
  · exact Or.inr pending

end Q484.QuantTheta
