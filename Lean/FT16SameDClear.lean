import Mathlib

namespace Q484.Quant

theorem ft16SameDClear :
    ∀ {ι K : Type} [Field K] [CharZero K]
      (f : MvPolynomial ι K) (D r d : ℕ) (H : ℝ),
      f ≠ 0 → f.totalDegree ≤ r → D ≠ 0 →
      (D : ℝ) ≤ H ^ (d * f.support.card) →
      (∀ m, IsIntegral ℤ ((MvPolynomial.C (D : K) * f).coeff m)) →
      MvPolynomial.C (D : K) * f ≠ 0 ∧
      (MvPolynomial.C (D : K) * f).totalDegree ≤ r ∧
      (∀ m, IsIntegral ℤ ((MvPolynomial.C (D : K) * f).coeff m)) ∧
      (D : ℝ) ≤ (H ^ d) ^ f.support.card := by
  intro ι K _ _ f D r d H hf hr hD hb hi
  refine ⟨mul_ne_zero (by simp [hD]) hf, ?_, hi, ?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hr)
  · rwa [← pow_mul]

end Q484.Quant
