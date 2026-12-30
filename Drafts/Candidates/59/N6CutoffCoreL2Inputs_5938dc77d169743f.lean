import Mathlib.MeasureTheory.Function.L2Space
namespace Q484.PositiveSection
open MeasureTheory
open scoped InnerProductSpace
theorem n6CutoffCoreL2Inputs :
∀ {X I E U : Type} [MeasurableSpace X] (μ : Measure X) [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ιU : E →ₗᵢ[ℝ] U) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (Dc : I → E →ₗ[ℝ] E) (u₀ : E) (cut f den : X → ℂ)
    (M : ℕ) (η G B₀ : ℝ) (A : I → ℝ) (W : I → X → ℂ),
    0 < η → 0 ≤ G → 0 ≤ B₀ → (∀ i, 0 ≤ A i) →
    (fun x => cut x * f x * den x ^ M) =ᵐ[μ] (Jlp (ιU u₀) : X → ℂ) →
    (∀ i, W i =ᵐ[μ] (Jlp (ιU (Dc i u₀)) : X → ℂ)) →
    Real.sqrt (∫ x, ‖cut x * f x * den x ^ M‖ ^ 2 ∂μ) ≤ B₀ * G →
    (∀ i, Real.sqrt (∫ x, ‖W i x‖ ^ 2 ∂μ) ≤ A i * η⁻¹ * (2 * η)^M * G) →
    MemLp (fun x => cut x * f x * den x ^ M) 2 μ ∧
    ‖u₀‖ ≤ B₀ * G ∧
    (∑ i, ‖Dc i u₀‖ ^ 2) ≤ (Real.sqrt (∑ i, (A i)^2) * η⁻¹ * (2 * η)^M * G)^2 := by
  intro X I E U _ μ _ _ _ _ _ ιU Jlp Dc u₀ cut f den M η G B₀ A W _ _ _ _ hp hw hc hd
  have energy (v : E) (g : X → ℂ) (hg : g =ᵐ[μ] (Jlp (ιU v) : X → ℂ)) :
      Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) = ‖v‖ := by
    have eq : (∫ x, ‖g x‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
      calc
        _ = ∫ x, ⟪Jlp (ιU v) x, Jlp (ιU v) x⟫_ℝ ∂μ := by
          apply integral_congr_ae
          filter_upwards [hg] with x hx
          change ‖g x‖ ^ 2 = ⟪Jlp (ιU v) x, Jlp (ιU v) x⟫_ℝ
          rw [hx, real_inner_self_eq_norm_sq]
        _ = ⟪Jlp (ιU v), Jlp (ιU v)⟫_ℝ := rfl
        _ = ‖v‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, Jlp.norm_map, ιU.norm_map]
    rw [eq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨(memLp_congr_ae hp).mpr (Lp.memLp _), (energy u₀ _ hp).symm.le.trans hc, ?_⟩
  calc
    _ ≤ ∑ i, (A i * η⁻¹ * (2 * η)^M * G)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) ((energy (Dc i u₀) _ (hw i)).symm.le.trans (hd i)) 2
    _ = _ := by
      simp only [mul_pow, ← Finset.sum_mul, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (A i)))]
end Q484.PositiveSection
