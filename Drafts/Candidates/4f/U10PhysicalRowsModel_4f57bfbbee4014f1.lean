import Q484.OneEquation.PhysicalRowCosts
import Q484.OneEquation.QualitativeSourceModel

set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem Q484.QuantTheta.u10PhysicalRowsModel :
open Q484.QuantTheta Q484.CompareFull Q484.Mixed Q484.Quant Q484.HeightGrid Q484.Upper Q484.Readout Q484.General Q484.MovingCompare Q484.Tensor Q484.OneEquation Q484.Arch Q484.Main Q484.Division Q484.Local Filter NumberField IsDedekindDomain in
open scoped Classical NumberField Matrix in
∀ {I₁ T₂ : Type} [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂] [Nonempty (I₁ ⊕ T₂)]
  (k d : ℕ) (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ)
  (v₁ : (I₁ ⊕ T₂) → ℂ), τ ≠ 0 → U₀.det ≠ 0 →
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [IsScalarTower ℚ L K]
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (D K₀ C₀ u T C E : ℝ) (e₁ : ℕ) (imag : L),
    imag^2 = -1 → 0 ≤ D → (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (m:ℝ)^e₁ →
    ∀ (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
    {V : Type} [AddCommGroup V] [DistribMulAction (K ≃ₐ[L] K) V]
    (label : (I₁ ⊕ T₂ → ZMod (m^k)) →+ V) (hi : Function.Injective label)
    (ho : ∀ y, m^k • y = 0 → ∃ x, label x = y)
    (Q : V) (hf : ∀ gal₀ : K ≃ₐ[L] K, gal₀ • (m^k • Q) = m^k • Q),
    (∀ gal₀, g gal₀ = reindexUnit ιe (globalLetter label hi ho Q hf gal₀)) →
    complexBallApproximation K →
    PhysicalRowCosts p v₀ k d m ιe 1 D K₀ C₀ u T C τ U₀ v₁ σ₀ ζ label hi ho Q hf →
    ModelAt L K k d m D e₁ 1 1 E K₀ C₀ u T 1 C ⊥ g (periodVector τ U₀ v₁ ∘ ιe) := by
  intro I₁ T₂ _ _ _ _ _ k d ιe τ U₀ v₁ hτ hU
  filter_upwards [Q484.QuantTheta.qualitativeSourceModel k ιe hτ hU v₁] with m model
  intro nz L K _ _ _ _ _ _ p _ v₀ _ _ D K₀ C₀ u T C E e₁ imag himag hD hfield
  intro g σ₀ ζ V _ _ label hi ho Q hf hg fw rows
  exact model (g := g) (E := E) imag himag hD hfield fw
    (Q484.QuantTheta.physicalSource k d m ιe 1 D K₀ C₀ u T C τ U₀ v₁ g σ₀ ζ
      label hi ho Q hf hg hτ hU
      (Q484.QuantTheta.physicalSourceOfCosts p v₀ k d m ιe 1 D K₀ C₀ u T C
        τ U₀ v₁ σ₀ ζ label hi ho Q hf fw rows))
