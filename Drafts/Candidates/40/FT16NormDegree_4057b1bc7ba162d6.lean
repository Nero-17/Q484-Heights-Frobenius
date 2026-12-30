import Q484.Quant.Height
import Q484.Quant.Norm

namespace Q484.Quant

theorem ft16NormDegree :
    ∀ {ι K L : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]
      [Field L] [CharZero L] [IsAlgClosure ℚ L] [Fintype (K →ₐ[ℚ] L)]
      (f : MvPolynomial ι K) {r d : ℕ} {H : ℝ}, f ≠ 0 → f.totalDegree ≤ r →
      1 ≤ H → (∀ m ∈ f.support, Q484.Quant.WeilHeightLE (f.coeff m) H d) →
      ∃ (D : ℕ) (q : MvPolynomial ι ℤ), D ≠ 0 ∧
        (D : ℝ) ≤ H ^ (d * f.support.card) ∧
        (∀ m, IsIntegral ℤ ((MvPolynomial.C (D : K) * f).coeff m)) ∧
        q ≠ 0 ∧ q.totalDegree ≤ Module.finrank ℚ K * r ∧
        MvPolynomial.map (algebraMap ℤ L) q =
          ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (MvPolynomial.C (D : K) * f) ∧
        (∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (MvPolynomial.C (D : K) * f)) ≠ 0 ∧
        (∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (MvPolynomial.C (D : K) * f)).totalDegree ≤
          Module.finrank ℚ K * r := by
  classical
  intro ι K L _ _ _ _ _ _ _ f r d H hf hr hH hw
  obtain ⟨D,hD,hb,hi⟩ := commonDenominator f (H ^ d)
    (pow_nonneg (zero_le_one.trans hH) _) (fun m hm => (weilHeightBounds hH (hw m hm)).1)
  have hn : MvPolynomial.C (D : K) * f ≠ 0 := mul_ne_zero (by simp [hD]) hf
  have hg : (MvPolynomial.C (D : K) * f).totalDegree ≤ r :=
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hr)
  obtain ⟨q,hq,hqd,he⟩ := conjugateProduct_integer (L := L)
    (MvPolynomial.C (D : K) * f) hn hi (le_refl (Module.finrank ℚ K)) hg
  refine ⟨D,q,hD,by rw [pow_mul]; exact hb,hi,hq,hqd,he,?_,?_⟩
  · refine Finset.prod_ne_zero_iff.mpr ?_
    intro σ _
    exact fun hz => hn (MvPolynomial.map_injective σ.toRingHom σ.injective
      (hz.trans (map_zero _).symm))
  · rw [← he]
    unfold MvPolynomial.totalDegree at hqd ⊢
    rw [MvPolynomial.support_map_of_injective q (show Function.Injective (algebraMap ℤ L) from Int.cast_injective)]
    exact hqd

end Q484.Quant
