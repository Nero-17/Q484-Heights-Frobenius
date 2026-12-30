import Q484.CompareFull.AutoData
import Q484.MixedFull.BoxRank
import Q484.Arch.Frequency
import Q484.QuantFull.ReceiveNodeWindow
import Q484.Arch.Axis

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
open Q484.Scales Q484.QuantTheta Q484.Arch Q484.Smooth Q484.Mixed
open scoped Classical
theorem Q484.CompareFull.u10FixedGridBoxAuto :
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
  (tangent : Matrix (Fin d) (Fin d) ℂ),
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
      AutoData (m := m) D E₀ (some accuracy) power K₀ C₀ g φ tensor x (poly v) U := by
  intro L K Vars _ _ _ _ _ _ _ _ k d m sz aux a br c s _ E₀ accuracy C₀ power tensor places grid poly matrix tangent
  intro D P R ℓ b₁ K₀ hC hw v hv i φ g x U left data
  obtain ⟨hl, hs, hn, hside⟩ := hw
  have hr : 0 < R := Nat.floor_pos.mpr hs
  have hP : 0 ≤ P := by
    unfold P D
    positivity
  have hbound := hside.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs hC) hP)
  have hK : (2:ℝ)^30 * ((2*d+b₁ : ℕ) : ℝ) ≤ K₀ := by
    unfold K₀ b₁ nodeK
    exact le_of_eq (by rw [← Nat.add_assoc, Nat.cast_add, mul_add])
  obtain ⟨V, ε, W, hVM, hM, hV, box, small, price⟩ := data
  refine ⟨V, JetIndex d (jetOrder m) × (Fin d → ℕ),
    fun _ => Q484.Arch.frequencyBox ℓ R, 3 * (ℓ * R ^ 40),
    hVM, hM, hV, by positivity, ?_, ?_⟩
  · intro r u w eq j
    change (u.1, fun l => axisLabel ℓ R (u.2 l)) =
      (w.1, fun l => axisLabel ℓ R (w.2 l)) at eq
    have he : u.1 = w.1 := (Prod.mk.inj eq).1
    have ha : axisLabel ℓ R (u.2 j) = axisLabel ℓ R (w.2 j) :=
      congrFun (Prod.mk.inj eq).2 j
    have h₁ := (axis_partition hl hr hn).2.1 _ _ ha
    have h₂ := (axis_partition hl hr hn).2.1 _ _ ha.symm
    unfold Q484.Arch.frequency
    rw [he]
    omega
  · refine ⟨hbound, ?_⟩
    intro r u
    obtain ⟨inv, err, B, Z, hi, cut, diag, rank, herr, hB⟩ := box r u
    exact ⟨inv, err, B, Z, hi, cut, diag, box_rank_decay hs rank hK,
      herr.trans (small r u), hB.trans (price r u)⟩
