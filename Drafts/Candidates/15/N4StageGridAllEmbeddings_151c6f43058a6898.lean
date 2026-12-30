import Q484.HeightFull.Rank61AllCModel

set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
open Q484.CompareFull Q484.CompareFull.Split Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta Q484.Signed Q484.Local Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix Filter Q484.Height.MarkedProjection Q484.HeightGrid.Direct Q484.Signed.Direct Q484.ReceivingFull Q484.Signed Q484.Division IsDedekindDomain NumberField Q484.Upper Q484.HeightFull
open scoped Classical

theorem Q484.CompareFull.Split.n4StageGridAllEmbeddings : (open Q484.CompareFull Q484.CompareFull.Split Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta Q484.Signed Q484.Local Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix Filter Q484.Height.MarkedProjection Q484.HeightGrid.Direct Q484.Signed.Direct Q484.ReceivingFull Q484.Signed Q484.Division IsDedekindDomain NumberField Q484.Upper Q484.HeightFull in
open scoped Classical in
∀ {d : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (r b : ℕ) (j seq : ℕ → ℕ) (power : ℕ) (budget C₁ E Cside γ : ℝ)
    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i))),
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)
    ∀ {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {F : Type} [Field F] [NumberField F] [Algebra Base F]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
    [Fintype (F ≃ₐ[L] F)] {Ξ Y : Type} [Fintype Y] [DecidableEq Y]
    {H length : ℕ}
    (letters : ↥(primesOverFinset place (𝓞 F)) → Ξ → Matrix Y Y (MvPolynomial (MarkParam I J) F))
    (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r))))
    , let res := fun (φ : F →ₐ[ℚ] ℂ) (a : L) => φ (algebraMap L F a)
    ∀ (sectionMap : Set.range res → (F →ₐ[ℚ] ℂ))
      (cover : ∀ φ : F →ₐ[ℚ] ℂ, ∃! g : F ≃ₐ[L] F,
        orbitEmbedding (sectionMap ⟨res φ, φ, rfl⟩) g = φ)
    (models : ∀ (z : Set.range res) (v : ↥(primesOverFinset place (𝓞 F))) (g : F ≃ₐ[L] F)
      {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ node : MarkParam I J → Fin grid,
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
        Q484.CompareFull.Four (relabelGroup g₀ S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (budget+4+6)) power ((2:ℝ)^30*(2*d+2:ℕ)+1) Cside C₁ S g₀ direction
          (orbitEmbedding (sectionMap z) g).toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (node a)))) H length (m^(2*r)) (gridS (2*r) m)),
    Q484.Scales.precision (exponent d (2*r)) m Δ * smoothR m ^ γ < ((m^2+1 : ℕ):ℝ) ∧
    ∀ (φ : F →ₐ[ℚ] ℂ) (v : ↥(primesOverFinset place (𝓞 F)))
      , ∀ node : MarkParam I J → Fin (m^2+1),
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
        Q484.CompareFull.Four (relabelGroup g₀ S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (budget+4+6)) power ((2:ℝ)^30*(2*d+2:ℕ)+1) Cside C₁ S g₀ direction
          φ.toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (node a)))) H length (m^(2*r)) (gridS (2*r) m)) := by
  intro d I J _ _ _ _ r b j seq power budget C₁ E Cside γ scale
  filter_upwards [Q484.HeightFull.rank61AllC scale (exponent d (2*r)) γ] with i hi
  intro m Δ Base _ _ place _ L _ _ _ F _ _ _ _ _ _ _ _ Ξ Y _ _ H length letters S res sectionMap cover models
  refine ⟨hi.2.2.1, ?_⟩
  intro φ v node
  obtain ⟨g, hg, _⟩ := cover φ
  have hm := models ⟨res φ, φ, rfl⟩ v g hi.1 hi.2.1 node
  rw [hg] at hm
  exact hm
