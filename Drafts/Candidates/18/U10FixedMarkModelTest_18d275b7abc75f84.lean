import Q484.MixedFull.CharacterTower
import Q484.SignedFull.RegActualEmbedding
import Q484.CompareFull.TransportLabels
import Q484.MixedFull.ArbitraryGrid

open scoped Classical Matrix NumberField
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

theorem Q484.Mixed.u10FixedMarkModelTest :
open Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut in
open Matrix in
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
  {I E : Type} [Fintype I] [DecidableEq I] [AddCommGroup E]
  [DistribMulAction (K ≃ₐ[L] K) E]
  (index : Fin d ≃ Q484.Main.Letter I)
  (label : (I → ZMod (m^k)) →+ E) (hi : Function.Injective label)
  (ho : ∀ y, (m^k) • y = 0 → ∃ v, label v = y)
  (Q : E) (hf : ∀ γ : K ≃ₐ[L] K, γ • ((m^k) • Q) = (m^k) • Q)
  (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
  (test : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)) → ((Fin k → Fin d) → ℂ) → Prop)
  (reps : Ideal (𝓞 K) → (Vars → Fin sz) → Finset (K →ₐ[ℚ] ℂ)),
  let mark := fun γ : K ≃ₐ[L] K => reindexUnit index (globalLetter label hi ho Q hf γ)
  (∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i, ∃ ψ : K →ₐ[L] ℂ, ψ.restrictScalars ℚ = φ) →
  (∀ v ∈ places, ∀ (i : Vars → Fin sz) (γ : K ≃ₐ[L] K),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      ArbitraryData (m := m) D E₀ (some accuracy) power K₀ C₀ (mark γ)
        (orbitEmbedding (σ₀.restrictScalars ℚ) γ) tensor x (poly v) U ∧
      test (relabelGroup (mark γ) S) (globalFullTransform U (fun r =>
        algebraMap L ℂ (MvPolynomial.eval (fun j => (x j : L)) (tensor r))))) →
  ∀ (ζ : K) (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Kˣ),
    Function.Injective χ →
    σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) → ζ ^ (m^k) = 1 →
    (∀ a y, (χ a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) →
    ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v i →
      ∃! γ : K ≃ₐ[L] K, orbitEmbedding (σ₀.restrictScalars ℚ) γ = φ ∧
        let x := fun a => grid v a (i a)
        let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
        let y := weightedSampleDirection φ tensor x U
        let h₁ := fun j => MvPolynomial.eval (fun a => (x a : K)) (MvPolynomial.map (algebraMap L K) (tensor j))
        let left₁ := fun r w => (poly v r w).map (MvPolynomial.eval (fun a => (x a : K)))
        Q484.CompareFull.LocalModel (m := m) D E₀ (some accuracy) power K₀ C₀ (mark γ) y
          φ.toRingHom divisionQ (fun _ => χ) h₁ ζ left₁ ∧
        test (relabelGroup (mark γ) S) y := by
  intro L K _ _ _ _ _ _ _ _ _ m Vars _ _ k d sz _ D E₀ accuracy power K₀ C₀
  intro σ₀ places grid tensor poly matrix tangent I E _ _ _ _ index label hi ho Q hf
  intro S test reps mark liftReps data ζ χ hinj hζ hroot hval v hv i φ hφ
  obtain ⟨ψ, rfl⟩ := liftReps v hv i φ hφ
  obtain ⟨γ, hγ⟩ := Q484.Signed.regActualEmbedding (Base := L)
    (σ₀.restrictScalars ℚ) (fun a => σ₀.commutes a) ψ
  have hg := data v hv i γ
  rw [hγ] at hg
  refine ⟨γ, ⟨hγ, ?_, ?_⟩, ?_⟩
  · exact Q484.Mixed.ArbitraryData.model (m := m) (k := k) (d := d) D E₀ (some accuracy)
      power K₀ C₀ (mark γ) (ψ.restrictScalars ℚ) σ₀.toRingHom χ tensor
      (fun a => grid v a (i a)) ζ (poly v) (fun _ : Fin k => (tangent * matrix.map
        (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (grid v j (i j) : ℂ))))ᵀ)
      hinj hζ hroot hval hg.1
  · have heq : ∀ x : L, ψ.restrictScalars ℚ (algebraMap L K x) = algebraMap L ℂ x :=
      fun x => ψ.commutes x
    simp only [Q484.CompareFull.weightedSampleDirection, heq]
    exact hg.2
  · intro δ hδ
    exact Q484.Quant.orbitEmbedding_injective (F := L) (σ₀.restrictScalars ℚ)
      (hδ.1.trans hγ.symm)
