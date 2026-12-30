import Q484.MixedFull.ArbitraryData
import Q484.OneEquation.GridSupply

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem Q484.OneEquation.n12DivisionGridNode :
open Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut in
open scoped Classical Matrix NumberField in
∀ {L K Vars : Type} [Field L] [Field K] [NumberField L] [NumberField K]
  [Algebra L K] [IsScalarTower ℚ L K] [Algebra L ℂ] [Fintype Vars] [DecidableEq Vars]
  {k d m sz : ℕ} [NeZero (m^k)] (D E₀ accuracy : ℝ) (power : ℕ) (K₀ C₀ : ℝ)
  (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
  (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Kˣ)
  (hχ : Function.Injective χ) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k)))
  (hroot : ζ ^ (m^k) = 1) (hval : ∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
  (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
  (reps : Ideal (𝓞 K) → (Vars → Fin sz) → Finset (K →ₐ[ℚ] ℂ))
  (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
  (poly : Ideal (𝓞 K) → Fin k × Fin ⌈(X m)^3⌉₊ → BoundedFrequency d m →
    Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k)))
      (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (MvPolynomial Vars K))
  (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
  (tangent : Matrix (Fin d) (Fin d) ℂ),
  let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
  let h₁ := fun v (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
  let left₁ := fun v (i : Vars → Fin sz) r w => (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : K)))
  (∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v i →
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      ArbitraryData (m := m) D E₀ (some accuracy) power K₀ C₀ g φ tensor x (poly v) U) →
  ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v i →
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      LocalModel (m := m) D E₀ (some accuracy) power K₀ C₀ g (weightedSampleDirection φ tensor x U)
        φ.toRingHom divisionQ (fun _ => χ) (h₁ v i) ζ (left₁ v i) := by
  intro L K Vars _ _ _ _ _ _ _ _ _ k d m sz _ D E₀ accuracy power K₀ C₀
  intro σ₀ ζ χ hχ hζ hroot hval places grid reps tensor poly matrix tangent
  intro tens h₁ left₁ data v hv i φ hφ
  obtain ⟨g, hg⟩ := data v hv i φ hφ
  refine ⟨g, ?_⟩
  exact Q484.Mixed.ArbitraryData.model (m := m) (k := k) (d := d)
    D E₀ (some accuracy) power K₀ C₀ g φ σ₀.toRingHom χ tensor
    (fun a => grid v a (i a)) ζ (poly v)
    (fun _ : Fin k => Matrix.transpose (tangent * matrix.map
      (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (grid v j (i j) : ℂ)))))
    hχ hζ hroot hval hg
