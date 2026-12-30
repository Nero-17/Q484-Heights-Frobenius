import Q484.Quant.Clear
import Q484.Quant.Norm

namespace Q484.Quant

theorem ft16OneDenHeight :
    ∀ {ι K L : Type} [Fintype ι] [Field K] [CharZero K] [FiniteDimensional ℚ K]
      [Field L] [CharZero L] [IsAlgClosure ℚ L] [Fintype (K →ₐ[ℚ] L)]
      (f : MvPolynomial ι K) (D d r : ℕ) (H : ℝ),
      Module.finrank ℚ K ≤ d →
      MvPolynomial.C (D : K) * f ≠ 0 →
      (MvPolynomial.C (D : K) * f).totalDegree ≤ r →
      (∀ m, IsIntegral ℤ ((MvPolynomial.C (D : K) * f).coeff m)) →
      (∀ q : MvPolynomial ι ℤ, MvPolynomial.map (algebraMap ℤ L) q =
        (∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (MvPolynomial.C (D : K) * f)) →
        ∀ m, |(q.coeff m : ℝ)| ≤
          ((f.support.card : ℝ) * (H ^ d) ^ (f.support.card + 1)) ^ Fintype.card (K →ₐ[ℚ] L)) →
      ((f.support.card : ℝ) * (H ^ d) ^ (f.support.card + 1)) ^ Fintype.card (K →ₐ[ℚ] L) ≤
        H ^ Q484.Quant.normHeightExponent (Fintype.card ι) r d →
      ∃ q : MvPolynomial ι ℤ, q ≠ 0 ∧ q.totalDegree ≤ d * r ∧
        MvPolynomial.map (algebraMap ℤ L) q =
          (∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (MvPolynomial.C (D : K) * f)) ∧
        ∀ m, |(q.coeff m : ℝ)| ≤ H ^ Q484.Quant.normHeightExponent (Fintype.card ι) r d := by
  classical
  intro ι K L _ _ _ _ _ _ _ _ f D d r H hd hg hdeg hi hprod hscale
  obtain ⟨q,hq,hqd,hmap⟩ := conjugateProduct_integer (L := L)
    (MvPolynomial.C (D : K) * f) hg hi hd hdeg
  exact ⟨q,hq,hqd,hmap,fun m => (hprod q hmap m).trans hscale⟩

end Q484.Quant
