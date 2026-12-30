import U10FixedGridBoxAuto
import Q484.CompareFull.AutoGrid
import Q484.MixedFull.RawArbitraryGrid

set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Q484.Scales Q484.QuantTheta Q484.Arch Q484.Smooth Q484.Mixed
open Q484.CompareFull Q484.Tensor Q484.Readout Q484.Upper Q484.Corners
open scoped Classical NumberField

theorem Q484.CompareFull.u10RepresentativeSharedTest :
open Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut in
open scoped Classical Matrix NumberField in
∀ {L K Vars : Type} [Field L] [NumberField L] [Algebra L ℂ]
  [Field K] [NumberField K] [Algebra L K] [IsScalarTower ℚ L K] [Fintype Vars]
  {k d m sz aux a br c s : ℕ} [NeZero (m^k)]
  (E₀ accuracy C₀ : ℝ) (power : ℕ)
  (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
  (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
  (poly : Ideal (𝓞 K) → Fin k × Fin ⌈(X m)^3⌉₊ → BoundedFrequency d m →
    Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k)))
      (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (MvPolynomial Vars K))
  (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
  (tangent : Matrix (Fin d) (Fin d) ℂ)
  (S : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k)))
  (test : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k)) → ((Fin k → Fin d) → ℂ) → Prop)
  (reps : Ideal (𝓞 K) → (Vars → Fin sz) → Finset (K →ₐ[ℚ] ℂ))
  (hext : ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i, ∀ b : L, φ (algebraMap L K b) = algebraMap L ℂ b)
  (n : ℕ) (hm : 1 ≤ m)
  (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
  (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Kˣ)
  (hχ : Function.Injective χ)
  (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
  (hval : ∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
  (hnode : ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i, ∀ j,
    ‖φ (MvPolynomial.eval (fun b => (grid v b (i b) : K))
      (MvPolynomial.map (algebraMap L K) (tensor j)))‖ ≤ (m:ℝ)^n),
  let D := (aux : ℝ)
  let P := (m:ℝ)*D^(2*exponent d k)
  let R := ⌊smoothR m⌋₊
  let ℓ := ⌈P * smoothR m ^ (Q484.QuantTheta.receiveExponent a k br (Q484.QuantTheta.nodeAccuracy E₀ accuracy))⌉₊
  let b₁ := 2 + Q484.QuantTheta.nodeRank c s 1
  let K₀ := Q484.QuantTheta.nodeK d c s 1
  Q484.QuantTheta.nodeC a k br E₀ accuracy ≤ C₀ →
  (0 < ℓ ∧ 1 ≤ smoothR m ∧ ℓ * R^40 ≤ m^k ∧
    ((3 * (ℓ * R^40) : ℕ) : ℝ) ≤ P * smoothR m ^ (Q484.QuantTheta.nodeC a k br E₀ accuracy)) →
  (∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ), ψ.restrictScalars ℚ ∈ reps v i →
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ,
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      let left := fun r u => (poly v r u).map (MvPolynomial.eval (fun j => (x j : K)))
      test (relabelGroup g S) (weightedSampleDirection (ψ.restrictScalars ℚ) tensor x U) ∧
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
      inv * ((left r u).map (ψ.restrictScalars ℚ).toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+b₁) * Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε r u ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W r u) ∧
    (∀ r u, ε r u ≤ (2:ℝ)^(-(P*(smoothR m)^((some accuracy : Option ℝ).elim 2 (fun t => max (E₀+3) t + 4))))) ∧
    (∀ r u, W r u ≤ (2:ℝ)^(P*(smoothR m)^C₀)))) →
  ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v i →
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ,
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      let left := fun r u => (poly v r u).map (MvPolynomial.eval (fun j => (x j : K)))
      let h₁ := fun j => MvPolynomial.eval (fun b => (x b : K)) (MvPolynomial.map (algebraMap L K) (tensor j))
      let y := weightedSampleDirection φ tensor x U
      AutoData (m := m) D E₀ (some accuracy) power K₀ C₀ g φ tensor x (poly v) U ∧
      ArbitraryData (m := m) D E₀ (some accuracy) (max power n) K₀ C₀ g φ tensor x (poly v) U ∧
      LocalModel D E₀ (some accuracy) (max power n) K₀ C₀ g y φ.toRingHom divisionQ
        (fun _ => χ) h₁ ζ left ∧ test (relabelGroup g S) y := by
  intro L K Vars _ _ _ _ _ _ _ _ k d m sz aux a br c s _ E₀ accuracy C₀ power tensor places grid poly matrix tangent
  intro S test reps hext n hm σ₀ ζ χ hχ hζ hroot hval hnode D P R ℓ b₁ K₀ hC hw boxes v hv i φ hφ
  let ψ : K →ₐ[L] ℂ := { φ.toRingHom with commutes' := hext v hv i φ hφ }
  have hrestrict : ψ.restrictScalars ℚ = φ := by ext b; rfl
  obtain ⟨g, witness⟩ := boxes v hv i ψ (hrestrict.symm ▸ hφ)
  rw [hrestrict] at witness
  obtain ⟨htest, data⟩ := witness
  have auto := u10FixedGridBoxAuto (k := k) (d := d) (m := m) (aux := aux)
    (a := a) (br := br) (c := c) (s := s) E₀ accuracy C₀ power tensor places grid poly matrix tangent
    hC hw v hv i φ g data
  have arb := autoData_model (m := m) (n := n) auto (hnode v hv i φ hφ) hm
  refine ⟨g, auto, arb, ?_, htest⟩
  exact ArbitraryData.model (m := m) D E₀ (some accuracy) (max power n) K₀ C₀ g φ
    σ₀.toRingHom χ tensor (fun b => grid v b (i b)) ζ (poly v) _ hχ hζ hroot hval arb
