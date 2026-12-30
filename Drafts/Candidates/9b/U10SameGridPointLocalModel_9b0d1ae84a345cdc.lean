import U10FixedGridBoxAuto
import Q484.CompareFull.TensorInputs

namespace Q484.CompareFull
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
open Filter
open Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut
open scoped Classical Matrix NumberField

theorem u10SameGridPointLocalModel
    {L Vars : Type} [Field L] [NumberField L] [Algebra L ℂ] [Fintype Vars]
    {k d : ℕ} (origin : (Fin k → Fin d) → L)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (gridPower : ℕ) :
  ∃ n : ℕ, ∀ᶠ m : ℕ in atTop,
  ∀ {K : Type} [Field K] [NumberField K] [Algebra L K] [IsScalarTower ℚ L K]
  {sz aux a br c s : ℕ} [NeZero (m^k)]
  (E₀ accuracy C₀ : ℝ) (power : ℕ)
  (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
  (poly : Ideal (𝓞 K) → Fin k × Fin ⌈(X m)^3⌉₊ → BoundedFrequency d m →
    Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k)))
      (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (MvPolynomial Vars K))
  (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
  (tangent : Matrix (Fin d) (Fin d) ℂ),
  ∀ (σ : K →+* ℂ)
    (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Kˣ)
    (ζ : K), Function.Injective χ →
    σ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) → ζ ^ (m^k) = 1 →
    (∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
    (∀ v ∈ places, ∀ j i, (grid v j i).natAbs ≤ m^gridPower) →
  let D := (aux : ℝ)
  let P := (m:ℝ)*D^(2*exponent d k)
  let R := ⌊smoothR m⌋₊
  let ℓ := ⌈P * smoothR m ^ (Q484.QuantTheta.receiveExponent a k br (Q484.QuantTheta.nodeAccuracy E₀ accuracy))⌉₊
  let b₁ := 2 + Q484.QuantTheta.nodeRank c s 1
  let K₀ := Q484.QuantTheta.nodeK d c s 1
  Q484.QuantTheta.nodeC a k br E₀ accuracy ≤ C₀ →
  (0 < ℓ ∧ 1 ≤ smoothR m ∧ ℓ * R^40 ≤ m^k ∧
    ((3 * (ℓ * R^40) : ℕ) : ℝ) ≤ P * smoothR m ^ (Q484.QuantTheta.nodeC a k br E₀ accuracy)) →
  ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      let left := fun r u => (poly v r u).map (MvPolynomial.eval (fun j => (x j : K)))
      (∃ (V : Fin k → Matrix (Fin d) (Fin d) ℂ)
        (ε W : (Fin k × Fin ⌈(X m)^3⌉₊) → BoundedFrequency d m → ℝ),
      (∀ t, V t * U t = 1) ∧
      (∀ t i j, ‖U t i j‖ ≤ (m:ℝ)^power) ∧
      (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) ∧
    (∀ (r : Fin k × Fin ⌈(X m)^3⌉₊) (u : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : (Multiplicative (Fin d → ZMod (m^k))) => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (U r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix (JetIndex d (jetOrder m) × (Fin d → Fin (m^k))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ) (err : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ) (B Z : Matrix (JetIndex d (jetOrder m) × (Fin d → Fin (m^k))) (JetIndex d (jetOrder m) × (Fin d → Fin (m^k))) ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+b₁) * Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε r u ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W r u) ∧
    (∀ r u, ε r u ≤ (2:ℝ)^(-(P*(smoothR m)^((some accuracy : Option ℝ).elim 2 (fun t => max (E₀+3) t + 4))))) ∧
    (∀ r u, W r u ≤ (2:ℝ)^(P*(smoothR m)^C₀))) →
      let h₁ := fun j => MvPolynomial.eval (fun a => (x a : K))
        (MvPolynomial.map (algebraMap L K) (tensor j))
      LocalModel D E₀ (some accuracy) (max power n) K₀ C₀ g
        (weightedSampleDirection φ tensor x U) φ.toRingHom divisionQ (fun _ => χ) h₁ ζ left := by
  obtain ⟨_, _, inputs⟩ := tensorInputs origin tensor
  obtain ⟨n, arch⟩ := inputs gridPower
  refine ⟨n, ?_⟩
  filter_upwards [arch, eventually_ge_atTop 1] with m bounds hm
  intro K _ _ _ _ sz aux a br c s _ E₀ accuracy C₀ power places grid poly matrix tangent
    σ χ ζ hχ hζ hroot hval hgrid D P R ℓ b₁ K₀ hC hw v hv i φ g x U left boxes
  have data := u10FixedGridBoxAuto (m := m) (aux := aux) (a := a) (br := br)
    (c := c) (s := s) E₀ accuracy C₀ power tensor places grid poly matrix tangent
    hC hw v hv i φ g boxes
  have hnode := (bounds K).2.2.2.2 x (fun j => hgrid v hv j (i j)) φ.toRingHom
  exact ArbitraryData.model (m := m) D E₀ (some accuracy) (max power n) K₀ C₀ g φ
    σ χ tensor x ζ (poly v) U hχ hζ hroot hval (autoData_model (m := m) (n := n) data hnode hm)

end Q484.CompareFull
