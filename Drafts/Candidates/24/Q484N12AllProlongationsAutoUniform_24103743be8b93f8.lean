import Q484.CompareFull.AutoData
import Q484.CompareFull.TensorInputs
import Q484N12AllProlongationsGridInputs

open Filter

theorem Q484.OneEquation.n12AllProlongationsAutoUniform :
open Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut in
open scoped Classical Matrix NumberField in
open Filter in
∀ {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
  (imag : L) (himag : imag ^ 2 = -1) {M : ℕ → ℕ} (hm : Tendsto M atTop atTop)
  {ηWeight : ℝ} (hηWeight : 0 < ηWeight),
  ∀ {Vars : Type} [Fintype Vars] [DecidableEq Vars] {k d : ℕ}
  (origin : (Fin k → Fin d) → L) (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (gridPower : ℕ),
  ∃ n : ℕ, ∀ᶠ j in atTop, ∀ (K : Type) [Field K] [NumberField K] [Algebra L K]
    [FiniteDimensional L K] [IsScalarTower ℚ L K],
    ∃ reps : Finset (K →ₐ[ℚ] ℂ),
    (∀ φ, φ ∈ reps ↔ ∃ ψ : K →ₐ[L] ℂ, ψ.restrictScalars ℚ = φ) ∧
    (∀ φ ∈ reps, conjEmbedding φ ∉ reps) ∧
    smoothR (M j) ^ (-ηWeight) * (Module.finrank ℚ K : ℝ) ≤ 2 * (reps.card : ℝ) ∧
    (∀ φ ∈ reps, ∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x) ∧
    let m := M j
    ∀ {sz : ℕ} [NeZero (m^k)] (D E₀ accuracy : ℝ) (power : ℕ) (K₀ C₀ : ℝ)
  (σ₀ : K →ₐ[L] ℂ) (ζ : K)
  (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
  (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
  (poly : Ideal (𝓞 K) → Fin k × Fin ⌈(X m)^3⌉₊ → BoundedFrequency d m →
    Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k)))
      (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (MvPolynomial Vars K))
  (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
  (tangent : Matrix (Fin d) (Fin d) ℂ),
  let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
  let h₁ := fun v (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
  let left₁ := fun v (i : Vars → Fin sz) r w => (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : K)))
  (∀ v ∈ places, ∀ a i, (grid v a i).natAbs ≤ m^gridPower) →
  (∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      AutoData (m := m) D E₀ (some accuracy) power K₀ C₀ g (ψ.restrictScalars ℚ) tensor x (poly v) U) →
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
  obtain ⟨_, _, inputs⟩ := Q484.CompareFull.tensorInputs origin tensor
  obtain ⟨n, arch⟩ := inputs gridPower
  refine ⟨n, ?_⟩
  filter_upwards [Q484.OneEquation.n12AllProlongationsGridInputs imag himag hm hηWeight,
    hm.eventually arch, hm.eventually (eventually_ge_atTop 1)] with j allNodes bounds hm₁
  intro K _ _ _ _ _
  obtain ⟨reps, hmem, hsep, hcard, hbase, nodes⟩ := allNodes K
  refine ⟨reps, hmem, hsep, hcard, hbase, ?_⟩
  intro m sz _ D E₀ accuracy power K₀ C₀ σ₀ ζ hζ hroot places grid poly matrix tangent
  intro tens h₁ left₁ hgrid data
  refine nodes (Vars := Vars) (k := k) (d := d) (sz := sz) D E₀ accuracy
    (max power n) K₀ C₀ σ₀ ζ hζ hroot places grid tensor poly matrix tangent ?_
  intro v hv i ψ
  obtain ⟨g, hg⟩ := data v hv i ψ
  exact ⟨g, Q484.CompareFull.autoData_model (m := m) (n := n) hg
    ((bounds K).2.2.2.2 (fun a => grid v a (i a)) (fun a => hgrid v hv a (i a))
      (ψ.restrictScalars ℚ).toRingHom) hm₁⟩
