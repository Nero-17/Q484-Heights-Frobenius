import FT16ActualClear
import FT16SameDClear
import Q484.Quant.Norm

namespace Q484.Quant

theorem ft16OneDenNorm :
    ∀ {ι K L : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]
      [Field L] [CharZero L] [IsAlgClosure ℚ L] [Fintype (K →ₐ[ℚ] L)]
      {r d : ℕ} (f : MvPolynomial ι K) (H : ℝ), Module.finrank ℚ K ≤ d →
      f ≠ 0 → f.totalDegree ≤ r → 1 ≤ H →
      (∀ m ∈ f.support, Q484.Quant.WeilHeightLE (f.coeff m) H d) →
      ∃ (p : (ι →₀ ℕ) → Polynomial ℤ) (a : (ι →₀ ℕ) → ℕ)
        (D : ℕ) (q : MvPolynomial ι ℤ),
        (∀ m ∈ f.support, Irreducible (p m) ∧ (p m).natDegree ≤ d ∧
          Polynomial.aeval (f.coeff m) (p m) = 0 ∧ 0 < a m ∧
          (p m).leadingCoeff = (a m : ℤ)) ∧
        D = ∏ m ∈ f.support, a m ∧ D ≠ 0 ∧ (D : ℝ) ≤ (H ^ d) ^ f.support.card ∧
        (∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ), IsNonarchimedean v → v (D : F) ≤ 1) ∧
        MvPolynomial.C (D : K) * f ≠ 0 ∧ (MvPolynomial.C (D : K) * f).totalDegree ≤ r ∧
        (∀ m, IsIntegral ℤ ((MvPolynomial.C (D : K) * f).coeff m)) ∧
        q ≠ 0 ∧ q.totalDegree ≤ d * r ∧
        MvPolynomial.map (algebraMap ℤ L) q =
          ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (MvPolynomial.C (D : K) * f) := by
  classical
  intro ι K L _ _ _ _ _ _ _ r d f H hd hf hr hH hw
  obtain ⟨p,a,D,hp,ha,hD,hb,hi,hv⟩ := ft16ActualClear f hH hw
  obtain ⟨hg,hdeg,hint,hpow⟩ := ft16SameDClear f D r d H hf hr hD hb hi
  obtain ⟨q,hq,hqd,hmap⟩ := conjugateProduct_integer (L := L)
    (MvPolynomial.C (D : K) * f) hg hint hd hdeg
  exact ⟨p,a,D,q,hp,ha,hD,hpow,hv,hg,hdeg,hint,hq,hqd,hmap⟩

end Q484.Quant
