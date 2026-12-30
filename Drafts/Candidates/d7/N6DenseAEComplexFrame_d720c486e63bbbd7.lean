import N6DenseCoreL2Realization
import N6AEFrameCoreEnergy
import N6ComplexHalfEnergy
namespace Q484.PositiveSection
open MeasureTheory
theorem n6DenseAEComplexFrame :
∀ {X I E U : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ιU : E →ₗᵢ[ℝ] U) (S : E →ₗ[ℝ] (X → ℂ)),
    DenseRange ιU → (∀ u, MemLp (S u) 2 μ) →
    (∀ u, (∫ x, ‖S u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2) →
    ∃ Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ,
    (∀ u, S u =ᵐ[μ] (Jlp (ιU u) : X → ℂ)) ∧
    ∀ (Dc : I → E →ₗ[ℝ] E) (u₀ : E) (χ : ℝ → ℝ) (f den : X → ℂ)
      (M : ℕ) (η A L G B₀ : ℝ) {n : ℕ} (v : I → Fin n → ℂ)
      (D : X → ((Fin n → ℂ) →L[ℝ] ℝ)),
    0 < η → 0 ≤ A → 0 ≤ L → 0 ≤ G → 0 ≤ B₀ →
    (∀ t, deriv χ t ≠ 0 → η ≤ t ∧ t ≤ 2 * η) →
    (∀ t, ‖deriv χ t‖ ≤ A * η⁻¹) →
    let g := fun x => (χ ‖den x‖ : ℂ) * f x * den x ^ M
    let W := fun i x => (((D x (v i) : ℂ) + Complex.I * (D x (Complex.I • v i) : ℂ)) / 2) * den x ^ M * f x
    let K := fun i => Real.sqrt (μ.real Set.univ) * (L * ‖v i‖) * A
    g =ᵐ[μ] S u₀ → (∀ i, W i =ᵐ[μ] S (Dc i u₀)) →
    Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ B₀ * G →
    (∀ᵐ x ∂μ, η ≤ ‖den x‖ → ‖den x‖ ≤ 2 * η → ‖f x‖ ≤ G) →
    (∀ᵐ x ∂μ, ∀ w, ‖D x w‖ ≤ (L * ‖w‖) * ‖deriv χ (‖den x‖)‖) →
    MemLp g 2 μ ∧ ‖u₀‖ ≤ B₀ * G ∧
    (∑ i, ‖Dc i u₀‖ ^ 2) ≤ (Real.sqrt (∑ i, (K i)^2) * η⁻¹ * (2 * η)^M * G)^2 ∧
    ((∀ x, η ≤ ‖den x‖ → ‖den x‖ ≤ 2 * η → ‖f x‖ ≤ G) →
     (∀ x w, ‖D x w‖ ≤ (L * ‖w‖) * ‖deriv χ (‖den x‖)‖) →
     (∀ i x, ‖W i x‖ ≤ (L * ‖v i‖) * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * ‖f x‖)) ∧
     (∀ i, Real.sqrt (∫ x, ‖W i x‖ ^ 2 ∂μ) ≤ K i * η⁻¹ * (2 * η)^M * G)) := by
  intro X I E U _ μ _ _ _ _ _ _ ιU S dense mem energy
  obtain ⟨Jlp, rep⟩ := n6DenseCoreL2Realization μ ιU S dense mem energy
  refine ⟨Jlp, rep, ?_⟩
  intro Dc u₀ χ f den M η A L G B₀ n v D he ha hl hg hb hs hd g W K hp hw hc hf hD
  have hp' := hp.trans (rep u₀)
  have hw' (i : I) := (hw i).trans (rep (Dc i u₀))
  have bound (i : I) : ∀ᵐ x ∂μ,
      ‖W i x‖ ≤ (L * ‖v i‖) * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * ‖f x‖) := by
    filter_upwards [hD] with x hx
    have h₁ := hx (v i)
    have h₂ := hx (Complex.I • v i)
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
  obtain ⟨mg, hu, sum⟩ := n6AEFrameCoreEnergy μ ιU Jlp Dc u₀ χ f den M η G B₀ A
    (fun i => L * ‖v i‖) W he hg hb ha (fun i => mul_nonneg hl (norm_nonneg _))
    hs hd hp' hw' hc hf bound
  refine ⟨mg, hu, sum, ?_⟩
  intro hf' hD'
  have result := n6ComplexHalfEnergy μ ιU Jlp Dc u₀ χ f den M η A L G B₀ v D
    he ha hl hg hb hs hd hf' hD' hp' hw' hc
  exact ⟨result.1, result.2.1⟩
end Q484.PositiveSection
