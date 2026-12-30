import Q484N12DivisionGridNode
import Q484.CompareFull.LiftGrid

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem Q484.OneEquation.n12FixedLiftDivisionNode :
open Q484.Local Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut in
open scoped Classical Matrix NumberField in
∀ {L K Vars : Type} [Field L] [Field K] [NumberField L] [NumberField K]
  [Algebra L K] [IsScalarTower ℚ L K] [Algebra L ℂ] [Fintype Vars] [DecidableEq Vars]
  {k d m sz : ℕ} [NeZero (m^k)] (D E₀ accuracy : ℝ) (power : ℕ) (K₀ C₀ : ℝ)
  (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
  (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Kˣ)
  (hχ : Function.Injective χ) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k)))
  (hroot : ζ ^ (m^k) = 1) (hval : ∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
  (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
  (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
  (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
  (tangent : Matrix (Fin d) (Fin d) ℂ),
  let I := JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))
  let Ω := (Fin k × Fin ⌈(X m)^3⌉₊) × BoundedFrequency d m
  ∀ (perm : Ideal (𝓞 K) → Equiv.Perm I) (raw : Ω → Matrix I I (MvPolynomial Vars K))
    (proj trim : Matrix I I K) (deleted : ℕ),
    ∀ (lift : Ideal (𝓞 K) → Ω → Matrix I I K),
    let poly := fun v r w => rightGrid (perm v) (raw (r,w)) trim (lift v (r,w))
    ∀ (hrank : ∀ v ∈ places, ∀ (u : Ω) (x : Vars → K) (σ : K →+* ℂ),
      (((poly v u.1 u.2).map (MvPolynomial.eval x)).map σ -
        ((waveShear (perm v) (raw u)).map (MvPolynomial.eval x)).map σ).rank ≤
        deleted + (1 - proj).rank + 2 * (1 - trim).rank),
  let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
  let h₁ := fun v (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
  let left₁ := fun v (i : Vars → Fin sz) r w => (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : K)))
  (∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      ArbitraryData (m := m) D E₀ (some accuracy) power K₀ C₀ g (ψ.restrictScalars ℚ) tensor x (poly v) U) →
  ∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ),
      let x := fun a => grid v a (i a)
      let U := fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
      LocalModel (m := m) D E₀ (some accuracy) power K₀ C₀ g (sampleDirection tensor x U)
        ψ.toRingHom divisionQ (fun _ => χ) (h₁ v i) ζ (left₁ v i) := by
  intro L K Vars _ _ _ _ _ _ _ _ _ k d m sz _ D E₀ accuracy power K₀ C₀
  intro σ₀ ζ χ hχ hζ hroot hval places grid tensor matrix tangent
  intro I Ω perm raw proj trim deleted lift poly hrank tens h₁ left₁ data v hv i ψ
  classical
  obtain ⟨g, hg⟩ := Q484.OneEquation.n12DivisionGridNode (m := m) (k := k) (d := d)
    D E₀ accuracy power K₀ C₀ σ₀ ζ χ hχ hζ hroot hval places grid
    (fun _ _ => {ψ.restrictScalars ℚ}) tensor poly matrix tangent
    (by
      intro w hw j φ hφ
      obtain rfl := Finset.mem_singleton.mp hφ
      exact data w hw j ψ)
    v hv i (ψ.restrictScalars ℚ) (Finset.mem_singleton_self _)
  refine ⟨g, ?_⟩
  have heq : ∀ z : L, (ψ.restrictScalars ℚ) (algebraMap L K z) = algebraMap L ℂ z :=
    fun z => ψ.commutes z
  simp only [Q484.CompareFull.weightedSampleDirection, heq] at hg
  exact hg
