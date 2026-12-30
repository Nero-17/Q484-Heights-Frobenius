import Q484.SignedFull.RegActualEmbedding
import Q484.OneEquation.GridSupply
import Q484.MixedFull.ArbitraryData

theorem Q484.OneEquation.n12MarkedGaloisGridInputs :
open Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut in
open scoped Classical Matrix NumberField in
open Filter in
∀ {L K : Type} [Field L] [NumberField L] [Algebra L ℂ]
  [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
  [IsScalarTower ℚ L K] [IsGalois L K] {m : ℕ}
  {Vars : Type} [Fintype Vars] [DecidableEq Vars]
  {k d sz : ℕ} [NeZero (m^k)] (D E₀ accuracy : ℝ) (power : ℕ) (K₀ C₀ : ℝ)
  (σ₀ : K →ₐ[L] ℂ)
  (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
  (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
  (poly : Ideal (𝓞 K) → Fin k × Fin ⌈(X m)^3⌉₊ → BoundedFrequency d m →
    Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k)))
      (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (MvPolynomial Vars K))
  (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
  (tangent : Matrix (Fin d) (Fin d) ℂ)
  (mark : Ideal (𝓞 K) → (Vars → Fin sz) → (K ≃ₐ[L] K) →
    (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
  (∀ v ∈ places, ∀ (i : Vars → Fin sz) (γ : K ≃ₐ[L] K),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      ArbitraryData (m := m) D E₀ (some accuracy) power K₀ C₀ (mark v i γ) (orbitEmbedding (σ₀.restrictScalars ℚ) γ) tensor x (poly v) U) →
  ∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
    ∃! γ : K ≃ₐ[L] K, orbitEmbedding (σ₀.restrictScalars ℚ) γ = ψ.restrictScalars ℚ ∧
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      ArbitraryData (m := m) D E₀ (some accuracy) power K₀ C₀ (mark v i γ) (ψ.restrictScalars ℚ) tensor x (poly v) U := by
  intro L K _ _ _ _ _ _ _ _ _ m Vars _ _ k d sz _ D E₀ accuracy power K₀ C₀
  intro σ₀ places grid tensor poly matrix tangent mark data v hv i ψ
  obtain ⟨γ, hγ⟩ := Q484.Signed.regActualEmbedding (Base := L)
    (σ₀.restrictScalars ℚ) (fun a => σ₀.commutes a) ψ
  refine ⟨γ, ⟨hγ, ?_⟩, ?_⟩
  · have hg := data v hv i γ
    rw [hγ] at hg
    exact hg
  · intro δ hδ
    exact Q484.Quant.orbitEmbedding_injective (F := L) (σ₀.restrictScalars ℚ)
      (hδ.1.trans hγ.symm)
