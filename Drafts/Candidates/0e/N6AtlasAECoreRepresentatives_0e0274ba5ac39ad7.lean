import N6DenseCoreL2Realization
namespace Q484.PositiveSection
open MeasureTheory Filter
theorem n6AtlasAECoreRepresentatives :
open MeasureTheory in
∀ {X V K I E U : Type} [MeasurableSpace X] [MeasurableSpace V] [Countable K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (μ : Measure X) (ν : Measure V) (A : K → Set X) (D : K → Set V)
    (z : K → X → V) (τ : K → V → X)
    (ιU : E →ₗᵢ[ℝ] U) (S : E →ₗ[ℝ] (X → ℂ)),
    DenseRange ιU → (∀ u, MemLp (S u) 2 μ) →
    (∀ u, (∫ x, ‖S u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2) →
    (∀ k, MeasurableSet (A k)) → (∀ᵐ x ∂μ, ∃ k, x ∈ A k) →
    (∀ k, Measurable (z k)) →
    (∀ k, (μ.restrict (A k)).map (z k) = ν.restrict (D k)) →
    (∀ k x, x ∈ A k → τ k (z k x) = x) →
    ∃ Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ, (∀ u, S u =ᵐ[μ] (Jlp (ιU u) : X → ℂ)) ∧
      ∀ (Dc : I → E →ₗ[ℝ] E) (u₀ : E) (χ : ℝ → ℝ) (f den : X → ℂ)
        (M : ℕ) (η G : ℝ) (B : I → ℝ) (W : I → X → ℂ),
        (∀ k, ∀ᵐ y ∂ν.restrict (D k),
          let x := τ k y
          (χ ‖den x‖ : ℂ) * f x * den x ^ M = S u₀ x ∧
          (η ≤ ‖den x‖ → ‖den x‖ ≤ 2 * η → ‖f x‖ ≤ G)) →
        (∀ i k, ∀ᵐ y ∂ν.restrict (D k),
          let x := τ k y
          W i x = S (Dc i u₀) x ∧
          ‖W i x‖ ≤ B i * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * ‖f x‖)) →
        (fun x => (χ ‖den x‖ : ℂ) * f x * den x ^ M) =ᵐ[μ] (Jlp (ιU u₀) : X → ℂ) ∧
        (∀ i, W i =ᵐ[μ] (Jlp (ιU (Dc i u₀)) : X → ℂ)) ∧
        (∀ᵐ x ∂μ, η ≤ ‖den x‖ → ‖den x‖ ≤ 2 * η → ‖f x‖ ≤ G) ∧
        (∀ i, ∀ᵐ x ∂μ, ‖W i x‖ ≤ B i * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * ‖f x‖)) := by
  intro X V K I E U _ _ _ _ _ _ _ μ ν A D z τ ιU S dense mem energy hA cover hz push left
  obtain ⟨Jlp,rep⟩ := n6DenseCoreL2Realization μ ιU S dense mem energy
  refine ⟨Jlp,rep,?_⟩
  intro Dc u₀ χ f den M η G B W hp hw
  have transfer (p : X → Prop) (h : ∀ k, ∀ᵐ y ∂ν.restrict (D k), p (τ k y)) :
      ∀ᵐ x ∂μ, p x := by
    have hlocal : ∀ᵐ x ∂μ, ∀ k, x ∈ A k → p x := by
      apply ae_all_iff.mpr
      intro k
      apply (ae_restrict_iff' (hA k)).mp
      have hm : ∀ᵐ y ∂(μ.restrict (A k)).map (z k), p (τ k y) := by
        rw [push k]
        exact h k
      have he : ∀ᵐ x ∂μ.restrict (A k), p (τ k (z k x)) :=
        ae_of_ae_map (hz k).aemeasurable hm
      filter_upwards [he, ae_restrict_mem (hA k)] with x hx hmem
      rwa [left k x hmem] at hx
    filter_upwards [cover,hlocal] with x hx h
    obtain ⟨k,hk⟩ := hx
    exact h k hk
  have product := transfer (fun x => (χ ‖den x‖ : ℂ) * f x * den x ^ M = S u₀ x ∧
    (η ≤ ‖den x‖ → ‖den x‖ ≤ 2 * η → ‖f x‖ ≤ G)) hp
  have derivs (i : I) := transfer (fun x => W i x = S (Dc i u₀) x ∧
    ‖W i x‖ ≤ B i * (‖deriv χ (‖den x‖)‖ * ‖den x‖ ^ M * ‖f x‖)) (hw i)
  refine ⟨?_,?_,product.mono (fun _ h => h.2),fun i => (derivs i).mono (fun _ h => h.2)⟩
  · filter_upwards [product, rep u₀] with x hx hr
    exact hx.1.trans hr
  · intro i
    filter_upwards [derivs i, rep (Dc i u₀)] with x hx hr
    exact hx.1.trans hr
end Q484.PositiveSection
