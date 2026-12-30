import Q484.Arch.Frequency
import Q484.MixedFull.BoxRank
import Q484N12RawBoxAutoUniform

open Filter Q484.Scales Q484.Smooth Q484.Mixed Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Readout Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

theorem Q484.OneEquation.n12IntegerBoxAutoUniform :
open Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut in
open scoped Classical Matrix NumberField in
open Filter in
∀ {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
  (imag : L) (himag : imag ^ 2 = -1) {M : ℕ → ℕ} (hm : Tendsto M atTop atTop)
  {ηWeight : ℝ} (hηWeight : 0 < ηWeight),
  ∀ {Vars : Type} [Fintype Vars] [DecidableEq Vars] {k d : ℕ}
  (origin : (Fin k → Fin d) → L) (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (gridPower : ℕ)
  (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
  (tangent : Matrix (Fin d) (Fin d) ℂ)
  (hD : tangent.det ≠ 0)
  (hdet : ∀ z : Vars → ℂ, (matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) z)).det = 1),
  ∃ power n : ℕ, ∀ᶠ j in atTop, ∀ (K : Type) [Field K] [NumberField K] [Algebra L K]
    [FiniteDimensional L K] [IsScalarTower ℚ L K],
    ∃ reps : Finset (K →ₐ[ℚ] ℂ),
    (∀ φ, φ ∈ reps ↔ ∃ ψ : K →ₐ[L] ℂ, ψ.restrictScalars ℚ = φ) ∧
    (∀ φ ∈ reps, conjEmbedding φ ∉ reps) ∧
    smoothR (M j) ^ (-ηWeight) * (Module.finrank ℚ K : ℝ) ≤ 2 * (reps.card : ℝ) ∧
    (∀ φ ∈ reps, ∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x) ∧
    let m := M j
    ∀ {sz : ℕ} [NeZero (m^k)] (D E₀ accuracy : ℝ) (K₀ C₀ : ℝ)
  (σ₀ : K →ₐ[L] ℂ) (ζ : K)
  (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
  (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
  (poly : Ideal (𝓞 K) → Fin k × Fin ⌈(X m)^3⌉₊ → BoundedFrequency d m →
    Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k)))
      (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (MvPolynomial Vars K)),
  let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
  let h₁ := fun v (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
  let left₁ := fun v (i : Vars → Fin sz) r w => (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : K)))
  (∀ v ∈ places, ∀ a i, (grid v a i).natAbs ≤ m^gridPower) →
  (1 ≤ smoothR m) →
  (∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      let G := Multiplicative (Fin d → ZMod (m^k))
      let R₀ := Fin k × Fin ⌈(X m)^3⌉₊
      let I₀ := JetIndex d (jetOrder m) × (Fin d → Fin (m^k))
      let A₀ := JetIndex d (jetOrder m) × G
      let R := ⌊smoothR m⌋₊
      ∃ ℓ a₀ : ℕ, 0 < ℓ ∧ ℓ * R^40 ≤ m^k ∧ (2:ℝ)^30 * (a₀:ℝ) ≤ K₀ ∧
          let X₀ := fun j => (x j : K)
          let left := fun (r : R₀) (u : BoundedFrequency d m) => (poly v r u).map (MvPolynomial.eval X₀)
          let P := (m:ℝ)*D^(2*exponent d k)
          ((3 * (ℓ * R^40) : ℕ) : ℝ) ≤ P*(smoothR m)^C₀ ∧
          (∀ r u,
            let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
              (symbolDirections (U r.1)) (Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
            ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
            inv * basis = 1 ∧
            inv * ((left r u).map (ψ.restrictScalars ℚ).toRingHom - err) * basis = B + Z ∧
            (∀ x y, Q484.Arch.frequencyBox ℓ R x ≠ Q484.Arch.frequencyBox ℓ R y → B x y = 0) ∧
            Z.rank * R^31 ≤ a₀ * Fintype.card A₀ ∧
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(max (E₀+3) accuracy + 4))) ∧
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*(smoothR m)^C₀))) →
  let q := divisionQ (α := Fin k) (β := Fin ⌈(X m)^3⌉₊) (N := m^k) (d := d)
  (∀ r, Function.Bijective (q r)) ∧
  (∀ r a c, q r (a*c) = q r a + q r c) ∧
  ∃ χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Kˣ,
    Function.Injective χ ∧ (∀ a c, χ (a*c) = χ a * χ c) ∧
    (∀ a y, (χ a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧
  ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps →
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      LocalModel (m := m) D E₀ (some accuracy) (max power n) K₀ C₀ g (weightedSampleDirection φ tensor x U)
        φ.toRingHom q (fun _ => χ) (h₁ v i) ζ (left₁ v i) := by
  intro L _ _ _ imag himag M hm ηWeight hηWeight Vars _ _ k d origin tensor gridPower
  intro matrix tangent hD hdet
  obtain ⟨power, n, hn⟩ := Q484.OneEquation.n12RawBoxAutoUniform imag himag hm hηWeight
    origin tensor gridPower matrix tangent hD hdet
  refine ⟨power, n, ?_⟩
  filter_upwards [hn] with j nodes
  intro K _ _ _ _ _
  obtain ⟨reps, hmem, hsep, hcard, hbase, models⟩ := nodes K
  refine ⟨reps, hmem, hsep, hcard, hbase, ?_⟩
  intro m sz _ D E₀ accuracy K₀ C₀ σ₀ ζ hζ hroot places grid poly
  intro tens h₁ left₁ hgrid hs raw
  refine models (sz := sz) D E₀ accuracy K₀ C₀ σ₀ ζ hζ hroot places grid poly hgrid ?_
  intro v hv i ψ
  obtain ⟨g, ℓ, a₀, hl, hn₀, ha, hside, boxes⟩ := raw v hv i ψ
  have hr : 0 < ⌊smoothR m⌋₊ := Nat.floor_pos.mpr hs
  refine ⟨g, JetIndex d (jetOrder m) × (Fin d → ℕ),
    fun _ => Q484.Arch.frequencyBox ℓ ⌊smoothR m⌋₊,
    3 * (ℓ * ⌊smoothR m⌋₊ ^ 40), by positivity, ?_, hside, ?_⟩
  · intro r x y h j
    have he := congrArg Prod.fst h
    change x.1 = y.1 at he
    have ha₁ := (Q484.Arch.axis_partition hl hr hn₀).2.1 (x.2 j) (y.2 j)
      (congrFun (congrArg Prod.snd h) j)
    have ha₂ := (Q484.Arch.axis_partition hl hr hn₀).2.1 (y.2 j) (x.2 j)
      (congrFun (congrArg Prod.snd h.symm) j)
    unfold Q484.Arch.frequency
    rw [he]
    omega
  · intro r u
    obtain ⟨inv, err, B, Z, hi, he, hb, hz, herr, hB⟩ := boxes r u
    exact ⟨inv, err, B, Z, hi, he, hb, Q484.Mixed.box_rank_decay hs hz ha, herr, hB⟩
