import N6FrameGlobalL2
import N6CutoffCoreL2Inputs
namespace Q484.PositiveSection
open MeasureTheory
theorem n6ComplexHalfEnergy :
open MeasureTheory in
∀ {X I E U : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ιU : E →ₗᵢ[ℝ] U) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (Dc : I → E →ₗ[ℝ] E) (u₀ : E) (χ : ℝ → ℝ) (f den : X → ℂ)
    (M : ℕ) (eta A L G B₀ : ℝ) {n : ℕ} (v : I → Fin n → ℂ)
    (D : X → ((Fin n → ℂ) →L[ℝ] ℝ)),
    0 < eta → 0 ≤ A → 0 ≤ L → 0 ≤ G → 0 ≤ B₀ →
    (∀ t, deriv χ t ≠ 0 → eta ≤ t ∧ t ≤ 2 * eta) →
    (∀ t, ‖deriv χ t‖ ≤ A * eta⁻¹) →
    (∀ x, eta ≤ ‖den x‖ → ‖den x‖ ≤ 2 * eta → ‖f x‖ ≤ G) →
    (∀ x w, ‖D x w‖ ≤ (L * ‖w‖) * ‖deriv χ (‖den x‖)‖) →
    let cut := fun x => (χ (‖den x‖) : ℂ)
    let W := fun i x => (((D x (v i) : ℂ) + Complex.I * (D x (Complex.I • v i) : ℂ)) / 2) * den x ^ M * f x
    let K := fun i => Real.sqrt (μ.real Set.univ) * (L * ‖v i‖) * A
    (fun x => cut x * f x * den x ^ M) =ᵐ[μ] (Jlp (ιU u₀) : X → ℂ) →
    (∀ i, W i =ᵐ[μ] (Jlp (ιU (Dc i u₀)) : X → ℂ)) →
    Real.sqrt (∫ x, ‖cut x * f x * den x ^ M‖ ^ 2 ∂μ) ≤ B₀ * G →
    (∀ i x, ‖W i x‖ ≤ (L * ‖v i‖) * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * ‖f x‖)) ∧
    (∀ i, Real.sqrt (∫ x, ‖W i x‖ ^ 2 ∂μ) ≤ K i * eta⁻¹ * (2 * eta)^M * G) ∧
    ‖u₀‖ ≤ B₀ * G ∧
    (∑ i, ‖Dc i u₀‖ ^ 2) ≤ (Real.sqrt (∑ i, (K i)^2) * eta⁻¹ * (2 * eta)^M * G)^2 := by
  intro X I E U _ μ _ _ _ _ _ _ ιU Jlp Dc u₀ χ f den M eta A L G B₀ n v D
  intro heta ha hl hg hb hs hd hf hD cut W K hp hw hc
  have point (i : I) (x : X) :
      ‖W i x‖ ≤ (L * ‖v i‖) * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * ‖f x‖) := by
    have h₁ := hD x (v i)
    have h₂ := hD x (Complex.I • v i)
    rw [norm_smul, Complex.norm_I, one_mul] at h₂
    have half : ‖((D x (v i) : ℂ) + Complex.I * (D x (Complex.I • v i) : ℂ)) / 2‖ ≤
        L * ‖v i‖ * ‖deriv χ (‖den x‖)‖ := by
      rw [norm_div, Complex.norm_ofNat]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, mul_two]
      exact add_le_add h₁ h₂
    dsimp only [W]
    rw [norm_mul, norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right half
      (pow_nonneg (norm_nonneg _) M)) (norm_nonneg _)).trans_eq (by ring)
  have energy (i : I) :
      Real.sqrt (∫ x, ‖W i x‖ ^ 2 ∂μ) ≤ K i * eta⁻¹ * (2 * eta)^M * G := by
    have hm : AEStronglyMeasurable (W i) μ :=
      ((Lp.memLp (Jlp (ιU (Dc i u₀)))).aestronglyMeasurable).congr (hw i).symm
    exact (n6FrameGlobalL2 μ χ A eta (L * ‖v i‖) G M ha heta
      (mul_nonneg hl (norm_nonneg _)) hg hs hd (fun x => ‖den x‖) (fun x => ‖f x‖)
      (fun x => ‖W i x‖) (fun _ => norm_nonneg _) hm.norm
      (fun x hx hy => by simpa only [abs_norm] using hf x hx hy)
      (fun x => by simpa only [abs_norm] using point i x)).2.2
  have hk (i : I) : 0 ≤ K i :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hl (norm_nonneg _))) ha
  exact ⟨point, energy, (n6CutoffCoreL2Inputs μ ιU Jlp Dc u₀ cut f den M eta G B₀ K W
    heta hg hb hk hp hw hc energy).2⟩
end Q484.PositiveSection
