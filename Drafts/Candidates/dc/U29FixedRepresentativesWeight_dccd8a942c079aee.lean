import Q484.OnePlaceFull.Size

namespace Q484.OnePlaceFull
open Filter Q484.Criterion Q484.Scales Q484.Smooth
open scoped Classical

theorem u29FixedRepresentativesWeight :
open Filter Q484.OnePlaceFull Q484.Criterion Q484.Scales Q484.Smooth in open scoped Classical in
(∀ (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (imag : B), imag ^ 2 = -1 →
 ∀ (seq : ℕ → ℕ), Tendsto seq atTop atTop →
 ∀ᶠ j in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra B F] [FiniteDimensional B F]
 (C : ℝ), 1 ≤ C →
 Disjoint (fixedSet B F) ((fixedSet B F).image conjEmbedding) ∧
 smoothR (seq j) ^ (-C) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((fixedSet B F).card : ℝ)) := by
  intro B _ _ _ imag himag seq hm
  filter_upwards [fixedRepresentativesEventually B imag himag hm,
    (smooth_top.comp hm).eventually (eventually_ge_atTop (1 : ℝ))] with j hj hR
  intro F _ _ _ _ C hC
  obtain ⟨hs, hw⟩ := hj F
  constructor
  · apply Finset.disjoint_left.mpr
    intro σ hσ he
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp he
    exact hs τ hτ hσ
  · have hr : 1 ≤ smoothR (seq j) := hR
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr
      (neg_le_neg hC)) (Nat.cast_nonneg (Module.finrank ℚ F))).trans hw

end Q484.OnePlaceFull
