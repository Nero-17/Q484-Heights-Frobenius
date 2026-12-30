import N6FrameGlobalL2
import N6CutoffCoreL2Inputs
namespace Q484.PositiveSection
open MeasureTheory
theorem n6AEFrameCoreEnergy :
open MeasureTheory in
∀ {X I E U : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ιU : E →ₗᵢ[ℝ] U) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (Dc : I → E →ₗ[ℝ] E) (u₀ : E) (χ : ℝ → ℝ) (f den : X → ℂ)
    (M : ℕ) (η G B₀ A : ℝ) (B : I → ℝ) (W : I → X → ℂ),
    0 < η → 0 ≤ G → 0 ≤ B₀ → 0 ≤ A → (∀ i, 0 ≤ B i) →
    (∀ t, deriv χ t ≠ 0 → η ≤ t ∧ t ≤ 2 * η) →
    (∀ t, ‖deriv χ t‖ ≤ A * η⁻¹) →
    (fun x => (χ ‖den x‖ : ℂ) * f x * den x ^ M) =ᵐ[μ] (Jlp (ιU u₀) : X → ℂ) →
    (∀ i, W i =ᵐ[μ] (Jlp (ιU (Dc i u₀)) : X → ℂ)) →
    Real.sqrt (∫ x, ‖(χ ‖den x‖ : ℂ) * f x * den x ^ M‖ ^ 2 ∂μ) ≤ B₀ * G →
    (∀ᵐ x ∂μ, η ≤ ‖den x‖ → ‖den x‖ ≤ 2 * η → ‖f x‖ ≤ G) →
    (∀ i, ∀ᵐ x ∂μ, ‖W i x‖ ≤ B i * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * ‖f x‖)) →
    MemLp (fun x => (χ ‖den x‖ : ℂ) * f x * den x ^ M) 2 μ ∧
    ‖u₀‖ ≤ B₀ * G ∧
    (∑ i, ‖Dc i u₀‖ ^ 2) ≤
      (Real.sqrt (∑ i, (Real.sqrt (μ.real Set.univ) * B i * A)^2) * η⁻¹ * (2 * η)^M * G)^2 := by
  intro X I E U _ μ _ _ _ _ _ _ ιU Jlp Dc u₀ χ f den M η G B₀ A B W he hg hb ha hB hs hd hp hw hc hf hder
  classical
  refine n6CutoffCoreL2Inputs μ ιU Jlp Dc u₀ (fun x => (χ ‖den x‖ : ℂ)) f den M η G B₀
    (fun i => Real.sqrt (μ.real Set.univ) * B i * A) W he hg hb
    (fun i => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hB i)) ha) hp hw hc ?_
  intro i
  let good := fun x => (η ≤ ‖den x‖ → ‖den x‖ ≤ 2 * η → ‖f x‖ ≤ G) ∧
    ‖W i x‖ ≤ B i * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * ‖f x‖)
  have hgood : ∀ᵐ x ∂μ, good x := hf.and (hder i)
  let w := fun x => if good x then ‖W i x‖ else (0 : ℝ)
  let g := fun x => if good x then ‖f x‖ else (0 : ℝ)
  have e : w =ᵐ[μ] (fun x => ‖W i x‖) := by
    filter_upwards [hgood] with x hx
    exact if_pos hx
  have hm : AEStronglyMeasurable w μ := by
    have hw' : AEStronglyMeasurable (W i) μ :=
      (Lp.stronglyMeasurable (Jlp (ιU (Dc i u₀)))).aestronglyMeasurable.congr (hw i).symm
    exact hw'.norm.congr e.symm
  have hfg : ∀ x, η ≤ ‖den x‖ → ‖den x‖ ≤ 2 * η → |g x| ≤ G := by
    intro x hl hu
    by_cases hx : good x
    · rw [show g x = ‖f x‖ from if_pos hx, abs_of_nonneg (norm_nonneg _)]
      exact hx.1 hl hu
    · simpa only [g, if_neg hx, abs_zero] using hg
  have hww : ∀ x, |w x| ≤ B i * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * |g x|) := by
    intro x
    by_cases hx : good x
    · rw [show w x = ‖W i x‖ from if_pos hx, show g x = ‖f x‖ from if_pos hx,
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact hx.2
    · simp only [w, g, if_neg hx, abs_zero, mul_zero, le_refl]
  have bound := (n6FrameGlobalL2 μ χ A η (B i) G M ha he (hB i) hg hs hd
    (fun x => ‖den x‖) g w (fun x => norm_nonneg _) hm hfg hww).2.2
  have eq : (∫ x, w x ^ 2 ∂μ) = ∫ x, ‖W i x‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [e] with x hx
    exact congrArg (fun t : ℝ => t ^ 2) hx
  rw [eq] at bound
  exact bound
end Q484.PositiveSection
