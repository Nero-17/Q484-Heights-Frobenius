import Q484.Quant.Height
import Q484.Quant.Transfer

namespace Q484.Quant

theorem ft16SameDProduct :
    ∀ {ι K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
      [Fintype (K →ₐ[ℚ] L)] (ec : L →+* ℂ) (f : MvPolynomial ι K)
      (D d : ℕ) (H : ℝ) (q : MvPolynomial ι ℤ), 1 ≤ H →
      (∀ m ∈ f.support, Q484.Quant.WeilHeightLE (f.coeff m) H d) →
      (D : ℝ) ≤ (H ^ d) ^ f.support.card →
      MvPolynomial.map (algebraMap ℤ L) q =
        (∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (MvPolynomial.C (D : K) * f)) →
      ∀ m, |(q.coeff m : ℝ)| ≤
        ((f.support.card : ℝ) * (H ^ d) ^ (f.support.card + 1)) ^ Fintype.card (K →ₐ[ℚ] L) := by
  classical
  intro ι K L _ _ _ _ _ ec f D d H q hH hw hD he m
  rw [← conjugateProduct_coeff_abs ec q (MvPolynomial.C (D : K) * f) he m]
  simpa only [Finset.card_univ] using
    conjugateProductBound f (fun σ : K →ₐ[ℚ] L => ec.comp σ.toRingHom)
      Finset.univ D (H ^ d) (pow_nonneg (zero_le_one.trans hH) d) hD
      (fun σ n hn => (weilHeightBounds hH (hw n hn)).2 (ec.comp σ.toRingHom)) m

end Q484.Quant
