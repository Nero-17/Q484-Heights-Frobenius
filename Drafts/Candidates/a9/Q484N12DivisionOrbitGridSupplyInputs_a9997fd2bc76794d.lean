import Q484.MixedFull.Character
import Q484.MixedFull.CharacterFrequency
import Q484.OneEquation.GridSupply
import Q484N12DivisionGridNode
import Q484N12GridOrbitHover

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem Q484.OneEquation.n12DivisionOrbitGridSupplyInputs :
open Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut in
open scoped Classical Matrix NumberField in
∀ {L K Vars : Type} [Field L] [Field K] [NumberField L] [NumberField K]
  [Algebra L K] [IsScalarTower ℚ L K] [Algebra L ℂ] [Fintype Vars] [DecidableEq Vars]
  {k d m sz : ℕ} [NeZero (m^k)] (D E₀ accuracy : ℝ) (power : ℕ) (K₀ C₀ : ℝ)
  (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
  (hσ₀ : ∀ x : L, σ₀ (algebraMap L K x) = algebraMap L ℂ x)
  (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
  (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
  (bad : Ideal (𝓞 K) → (Vars → Fin sz) → Finset (K ≃ₐ[L] K))
  (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
  (poly : Ideal (𝓞 K) → Fin k × Fin ⌈(X m)^3⌉₊ → BoundedFrequency d m →
    Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k)))
      (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (MvPolynomial Vars K))
  (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
  (tangent : Matrix (Fin d) (Fin d) ℂ),
  let reps := fun v i => (bad v i).image (orbitEmbedding σ₀)
  let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
  let h₁ := fun v (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
  let left₁ := fun v (i : Vars → Fin sz) r w => (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : K)))
  (∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v i →
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      ArbitraryData (m := m) D E₀ (some accuracy) power K₀ C₀ g φ tensor x (poly v) U) →
  let q := divisionQ (α := Fin k) (β := Fin ⌈(X m)^3⌉₊) (N := m^k) (d := d)
  (∀ r, Function.Bijective (q r)) ∧
  (∀ r a c, q r (a*c) = q r a + q r c) ∧
  (∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i, ∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x) ∧
  ∃ χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Kˣ,
    Function.Injective χ ∧ (∀ a c, χ (a*c) = χ a * χ c) ∧
    (∀ a y, (χ a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧
  ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v i →
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      LocalModel (m := m) D E₀ (some accuracy) power K₀ C₀ g (weightedSampleDirection φ tensor x U)
        φ.toRingHom q (fun _ => χ) (h₁ v i) ζ (left₁ v i) := by
  intro L K Vars _ _ _ _ _ _ _ _ _ k d m sz _ D E₀ accuracy power K₀ C₀
  intro σ₀ ζ hσ₀ hζ hroot places grid bad tensor poly matrix tangent
  intro reps tens h₁ left₁ data q
  obtain ⟨χ, hχ, hmul, hval⟩ :=
    Q484.Mixed.divisionCharacter (N := m^k) (d := d) σ₀.toRingHom ζ hζ hroot
  refine ⟨fun r => Q484.Mixed.divisionQ_bijective (N := m^k) (d := d) r,
    fun r a c => Q484.Mixed.divisionQ_mul r a c, ?_, χ, hχ, hmul, hval, ?_⟩
  · intro v hv i φ hφ x
    exact DFunLike.congr_fun
      (Q484.OneEquation.n12_grid_orbit_hover places σ₀ hσ₀ bad v hv i φ hφ) x
  · exact Q484.OneEquation.n12DivisionGridNode (m := m) (d := d) (k := k)
      D E₀ accuracy power K₀ C₀ σ₀ ζ χ hχ hζ hroot hval places grid reps
      tensor poly matrix tangent data
