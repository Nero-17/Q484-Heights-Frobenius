import N12SplitMovingProduct
import N12SplitMovingKernel
import N12SingleMovingKernelInverse
open Q484 Q484.Height Q484.HeightGrid Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal Q484.JointCrystal Q484.FourierCut Matrix Filter
open scoped Classical Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384
theorem Q484.HeightGrid.singleSplitOuterBoundsN12 :
∀ {d D : ℕ} {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (PairIndex I)] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (f : Col I (PairIndex I) ≃ Fin D) (single : Fin d ≃ SingleCol I (PairIndex I))
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (χ q : ∀ i : I ⊕ (Bool × Fin 2), Labels (upperMarks (I := I)) i → ℂ),
    Ω₀.det = modeTau → Ω.det = modeTau →
    let A := algebraicMatrix ((modeColumns I).trans f) χ q
      (manyNodeSplitPeriods f Ω₀ Ω b γ) (columnFlip ∘ f.symm)
    let W := (modeTau⁻¹ • A).submatrix f f
    let T := ((jetSymbol A)ᵀ).submatrix f f
    let M₀ := ((singleMatrix T).submatrix single single)ᵀ
    let D₁ := ((singleMatrix W).submatrix single single)ᵀ
    D₁ * M₀ = 1 ∧
      ∀ᶠ m : ℕ in atTop, 1 ≤ (m : ℝ) ∧
        (∀ i j, ‖M₀ i j‖ ≤ (m : ℝ)) ∧ (∀ i j, ‖D₁ i j‖ ≤ (m : ℝ)) := by
  intro d D I _ _ _ _ _ f single Ω₀ Ω b γ χ q h₀ hΩ A W T M₀ D₁
  have wt : W * T = 1 := splitMovingProductN12 f Ω₀ Ω b γ χ q h₀ hΩ
  have keep : ∀ x : Col I (PairIndex I) → ℂ, x ∘ selectCol = 0 →
      (W *ᵥ x) ∘ selectCol = 0 := splitMovingKernelN12 f Ω₀ Ω b γ χ q
  have right := singleMovingKernelInverseN12 T W wt keep
  constructor
  · apply mul_eq_one_comm.mp
    change ((singleMatrix T)ᵀ).submatrix single single *
      ((singleMatrix W)ᵀ).submatrix single single = 1
    rw [Matrix.submatrix_mul_equiv, right, Matrix.submatrix_one_equiv]
  · have bound (B : Matrix (Fin d) (Fin d) ℂ) :
        ∀ᶠ m : ℕ in atTop, ∀ i j, ‖B i j‖ ≤ (m : ℝ) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      exact (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop).eventually
        (eventually_ge_atTop ‖B i j‖)
    filter_upwards [eventually_ge_atTop (1 : ℕ), bound M₀, bound D₁] with m hm hM hD
    exact ⟨by exact_mod_cast hm, hM, hD⟩
