import Mathlib
import Q484.Tensor.PadicAction

namespace Q484.Crystal
noncomputable section

private theorem n22CompareOpen {K L : Type} [NormedField K] [NormedField L]
    (g : K ≃+* L) (hg : Continuous g) (x : K) (hx : ‖x‖ < 1) :
    ‖g x‖ < 1 := by
  apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
  simpa only [Function.comp_def, map_pow, map_zero] using
    (hg.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr hx)

private theorem n22CompareBalls (p : ℕ) [Fact p.Prime] (K : Type)
    [NormedField K] [Algebra ℚ_[p] K] [ContinuousSMul ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : Type) [NormedField L] [Algebra ℚ_[p] L] [ContinuousSMul ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L]
    (g : K ≃ₐ[ℚ_[p]] L) :
    (∀ x, ‖g x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (∀ x, ‖g x‖ < 1 ↔ ‖x‖ < 1) := by
  have h : ∀ x, ‖g x‖ < 1 ↔ ‖x‖ < 1 := by
    intro x
    constructor
    · intro hx
      have hy := n22CompareOpen g.symm.toRingEquiv g.symm.toLinearMap.continuous_of_finiteDimensional
          (g x) hx
      change ‖g.symm (g x)‖ < 1 at hy
      rwa [AlgEquiv.symm_apply_apply] at hy
    · exact n22CompareOpen g.toRingEquiv g.toLinearMap.continuous_of_finiteDimensional x
  refine ⟨?_, h⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hpos := norm_pos_iff.mpr hx
  have hgpos := norm_pos_iff.mpr (show g x ≠ 0 from fun he => hx (g.injective (he.trans (map_zero g).symm)))
  have hi := h x⁻¹
  rw [map_inv₀, norm_inv, norm_inv, inv_lt_one₀ hgpos, inv_lt_one₀ hpos] at hi
  exact not_lt.symm.trans (hi.not.trans not_lt)

theorem n22NormalizedCompletion :
  ∀ (F : Type) [Field F] [NumberField F]
  (p : ℕ) [Fact p.Prime]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
  [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})],
  ∃ (L : Type) (_ : NormedField L) (_ : NormedAlgebra (Padic p) L)
    (_ : CompleteSpace L) (_ : IsUltrametricDist L) (_ : CharZero L)
    (g : v.adicCompletion F ≃+* L),
    ‖(p : L)‖ = 1 / (p : ℝ) ∧
    (∀ x, ‖g x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
    (∀ x, ‖g x‖ < 1 ↔ ‖x‖ < 1) := by
  intro F _ _ p _ v _
  obtain ⟨alg, hsmul⟩ := Q484.Tensor.padic_completion_action p v
  letI := alg
  letI := hsmul
  letI := Q484.Tensor.padic_completion_finite p v
  have compare := n22CompareBalls p (v.adicCompletion F)
  letI := spectralNorm.nontriviallyNormedField ℚ_[p] (v.adicCompletion F)
  letI : NormedField (v.adicCompletion F) := (spectralNorm.nontriviallyNormedField ℚ_[p] (v.adicCompletion F)).toNormedField
  letI := spectralNorm.normedAlgebra ℚ_[p] (v.adicCompletion F)
  letI : IsUltrametricDist (v.adicCompletion F) := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  letI : ProperSpace (v.adicCompletion F) :=
    FiniteDimensional.proper ℚ_[p] (v.adicCompletion F)
  refine ⟨v.adicCompletion F, inferInstance, inferInstance, inferInstance, inferInstance,
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (v.adicCompletion F)).injective,
    RingEquiv.refl _, ?_, ?_⟩
  · rw [← map_natCast (algebraMap ℚ_[p] (v.adicCompletion F)) p, norm_algebraMap',
      Padic.norm_p, one_div]
  · exact compare (v.adicCompletion F) AlgEquiv.refl

end
end Q484.Crystal
