import N6AtlasSupportLinearCore
import N6CoreDiagonalPairEnergy
import N6DenseCoreL2Realization
namespace Q484.PositiveSection
open MeasureTheory
open scoped InnerProductSpace
theorem n6AtlasCommonCoreRepresentatives :
∀ {X V K E U : Type} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (μ : Measure X) (A : K → Set X) (ρ : K → X → ℝ)
    (e : K → X → V) (F : K → E →ₗ[ℝ] (V → ℂ))
    (S : E → X → ℂ) (r : K → X → ℂ) (ιU : E →ₗᵢ[ℝ] U),
    (∀ x, ∃ k, 0 < ρ k x) → (∀ k, tsupport (ρ k) ⊆ A k) →
    (∀ k u x, x ∈ A k → S u x = r k x * F k u (e k x)) →
    (∀ u, AEStronglyMeasurable (S u) μ) →
    (∀ u, ⟪u, u⟫_ℝ = (∫ x, S u x * star (S u x) ∂μ).re) →
    DenseRange ιU →
    (∀ x, ∃ k, x ∈ A k) ∧ (∀ᵐ x ∂μ, ∃ k, x ∈ A k) ∧
    ∃ T : E →ₗ[ℝ] (X → ℂ), (∀ u, T u = S u) ∧
      (∀ u, (∫ x, ‖S u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2) ∧
      ∃ Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ,
        (∀ u, S u =ᵐ[μ] (Jlp (ιU u) : X → ℂ)) ∧
        ∀ (u : E) (g : X → ℂ), g =ᵐ[μ] S u →
          MemLp g 2 μ ∧ g =ᵐ[μ] (Jlp (ιU u) : X → ℂ) := by
  intro X V K E U _ _ _ _ _ _ μ A ρ e F S r ιU hp inside frame hm pair dense
  obtain ⟨cover, aeCover, T, hT⟩ := n6AtlasSupportLinearCore μ A ρ e F S r hp inside frame
  have hmeas : ∀ u, AEStronglyMeasurable (T u) μ := by
    intro u
    rw [hT u]
    exact hm u
  have hpair : ∀ u, ⟪u, u⟫_ℝ = (∫ x, T u x * star (T u x) ∂μ).re := by
    intro u
    rw [hT u]
    exact pair u
  obtain ⟨mem, energy⟩ := n6CoreDiagonalPairEnergy μ T hmeas hpair
  obtain ⟨Jlp, rep⟩ := n6DenseCoreL2Realization μ ιU T dense mem energy
  refine ⟨cover, aeCover, T, hT, ?_, Jlp, ?_, ?_⟩
  · intro u
    rw [← hT u]
    exact energy u
  · intro u
    rw [← hT u]
    exact rep u
  · intro u g hg
    rw [← hT u] at hg
    exact ⟨(mem u).ae_eq hg.symm, hg.trans (rep u)⟩
end Q484.PositiveSection
