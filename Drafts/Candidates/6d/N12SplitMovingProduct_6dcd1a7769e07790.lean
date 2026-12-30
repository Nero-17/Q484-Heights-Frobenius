import Q484.SingleCrystal.ChainManySplitPeriods
open Q484 Q484.Height Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal Q484.JointCrystal Q484.FourierCut Matrix in
open scoped Classical Matrix in
theorem Q484.HeightGrid.splitMovingProductN12 :
∀ {d : ℕ} {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (PairIndex I)] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (χ q : ∀ i : I ⊕ (Bool × Fin 2), Labels (upperMarks (I := I)) i → ℂ),
    let A := algebraicMatrix ((modeColumns I).trans f) χ q
      (manyNodeSplitPeriods f Ω₀ Ω b γ) (columnFlip ∘ f.symm)
    let W := (modeTau⁻¹ • A).submatrix f f
    let T := ((jetSymbol A)ᵀ).submatrix f f
    Ω₀.det = modeTau → Ω.det = modeTau → W * T = 1 := by
  intro d I _ _ _ _ _ f Ω₀ Ω b γ χ q A W T h₀ hΩ
  have hu : IsUnit A.det :=
    algebraic_unit ((modeColumns I).trans f) χ q (manyNodeSplitPeriods f Ω₀ Ω b γ)
      (columnFlip ∘ f.symm) (manyNodeSplitUnit f Ω₀ Ω b γ h₀ hΩ)
  have h : (modeTau⁻¹ • A) * (jetSymbol A)ᵀ = 1 := by
    rw [jetSymbol, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_nonsing_inv A hu, inv_smul_smul₀ tau_ne]
  unfold W T
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]
