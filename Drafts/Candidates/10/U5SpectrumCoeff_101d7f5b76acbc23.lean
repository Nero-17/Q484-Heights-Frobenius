import Q484.Smooth.Principal

namespace Q484.Sampling
open Q484.Smooth
open scoped NumberField

theorem u5SpectrumCoeff {F A : Type} [Field F] [NumberField F]
    (ζ : F) {n : ℕ} (hn : 0 < n) (hz : ζ^n = 1)
    (s : Finset A) (c : A → F) (phase : A → ℕ)
    (J : Ideal (𝓞 F)) (hc : ∀ a ∈ s, IdealClears J (c a))
    (B : ℝ) (hb : ∀ τ : F →+* ℂ, ∑ a ∈ s, ‖τ (c a)‖ ≤ B) :
    IdealClears J (∑ a ∈ s, c a * ζ^(phase a)) ∧
      ∀ τ : F →+* ℂ, ‖τ (∑ a ∈ s, c a * ζ^(phase a))‖ ≤ B := by
  have hint : IsIntegral ℤ ζ := by
    apply IsIntegral.of_pow hn
    rw [hz]
    exact isIntegral_one
  constructor
  · apply IdealClears.sum
    intro a ha
    have hi : IdealClears (1 : Ideal (𝓞 F)) (ζ^(phase a)) := by
      intro b _
      refine ⟨b * (⟨ζ^(phase a), hint.pow _⟩ : 𝓞 F), ?_⟩
      rw [map_mul]
      rfl
    simpa only [mul_one] using (hc a ha).mul hi
  · intro τ
    have hroot : ‖τ ζ‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
      rw [← norm_pow, ← map_pow, hz, map_one, norm_one, one_pow]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_trans ?_ (hb τ))
    apply Finset.sum_le_sum
    intro a _
    rw [map_mul, norm_mul, map_pow, norm_pow, hroot, one_pow, mul_one]

end Q484.Sampling
