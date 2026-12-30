import Mathlib.MeasureTheory.Function.L2Space
namespace Q484.PositiveSection
open MeasureTheory
open scoped InnerProductSpace
theorem n6CoreDiagonalPairEnergy :
∀ {X E : Type} [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : E →ₗ[ℝ] (X → ℂ)),
    (∀ u, AEStronglyMeasurable (S u) μ) →
    (∀ u, ⟪u, u⟫_ℝ = (∫ x, S u x * star (S u x) ∂μ).re) →
    (∀ u, MemLp (S u) 2 μ) ∧
    (∀ u, (∫ x, ‖S u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2) := by
  intro X E _ μ _ _ S hm pairing
  have energy (u : E) : (∫ x, ‖S u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
    have h := pairing u
    have point (x : X) : S u x * star (S u x) = ((‖S u x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' _
    simp only [real_inner_self_eq_norm_sq, point, integral_complex_ofReal, Complex.ofReal_re] at h
    exact h.symm
  refine ⟨?_, energy⟩
  intro u
  rw [memLp_two_iff_integrable_sq_norm (hm u)]
  by_cases hu : u = 0
  · subst u
    simp
  · by_contra hn
    have hz := energy u
    rw [integral_undef hn] at hz
    exact (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hu))) hz.symm
end Q484.PositiveSection
