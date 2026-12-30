import Q484.SingleCrystal.ChainDoubleInput
import Q484.SingleCrystal.ChainManySplitPeriods
import Q484.HeightComplex.PointManyGrid
open Q484 Q484.JointCrystal Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem Q484.JointCrystal.singleSplitAxesGoodN12 :
∀ {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DecidableEq F]  {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
    [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E] [DistribMulAction (F ≃ₐ[K] F) A₀]
    [DistribMulAction (F ≃ₐ[K] F) A₁] [NumberField K] [NumberField F]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (charts : (I ⊕ (Bool × Fin 2)) → EllipticChart (Labels (upperMarks (I := I)))) (periods : (I ⊕ (Bool × Fin 2)) → FW.Periods)
    (imag : K) (g₂ : (I ⊕ (Bool × Fin 2)) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K)
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, (Labels (upperMarks (I := I))) i → F)
    (τ₀ : F →ₐ[ℚ] ℂ)
    (chain : ChainDoubleInput P₀ Q hQ basis β₀ β idx Ω₀ Ω b γ charts periods imag g₂ Y
      W₀ W₁ base mark φ₀ φ₁ vec tor τ₀),
    Ω₀.det = modeTau → Ω.det = modeTau →
    let e := (modeColumns I).trans idx.symm
    let periodsMatrix := manyNodeSplitPeriods idx.symm Ω₀ Ω b γ
    let Z := periodForms e periodsMatrix (columnFlip ∘ idx)
    let M := jetSymbol (algebraicMatrix e (fun i j => (charts i).ζ ((charts i).q i j))
      (fun i => (charts i).q i) periodsMatrix (columnFlip ∘ idx))
    let a := standardFrame (L := K) e
    let σ := τ₀.toRingHom.comp (algebraMap K F)
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx (manyNodeDoubleGood base mark)
    let values := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    (∀ i, σ (g₂ i) = (charts i).g₂) ∧
    (∀ i j, σ (Y i j) = (charts i).Y ((charts i).q i j)) ∧
    (∀ l, Z.x (symbolDirections M l) = σ (a l).scalar) ∧
    (∀ i l, Z.z i (symbolDirections M l) = σ ((a l).z i)) ∧
    (∀ i l, Z.t i (symbolDirections M l) = σ ((a l).t i)) ∧
    (∀ i j l, Z.γ i j (symbolDirections M l) =
      σ ((a l).alpha i j) - (charts i).ζ ((charts i).q i j) * σ ((a l).z i) +
        (charts i).q i j * σ ((a l).t i)) ∧
    ∀ y : Multiplicative (Fin d → ZMod N), (∀ i, ∀ u ∈ hpPoleMarks (charts i) i, ∀ t,
      Z.z i (hpComplexCenter y) - u ≠ FW.period (periods i) t) →
      keep y.toAdd ∧ GridManyValues τ₀.toRingHom (values y.toAdd) Z charts
        (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N y.toAdd) j : ℂ)) := by
  intro I E A₀ A₁ F K _ _ _ _ _ _ _ _ N _ P₀ Q hQ basis β₀ β d _ _ idx _ _ _ _ _ _
    Ω₀ Ω b γ charts periods imag g₂ Y W₀ W₁ base mark φ₀ φ₁ vec tor τ₀ chain h₀ hΩ
    e periodsMatrix Z M a σ keep values
  obtain ⟨hx,hz,ht,hg⟩ := frame_axes e (fun i j => (charts i).ζ ((charts i).q i j))
    (fun i => (charts i).q i) periodsMatrix (columnFlip ∘ idx) σ
    (manyNodeSplitUnit idx.symm Ω₀ Ω b γ h₀ hΩ)
  have pack := chain.2.2.2.2.2.2.2
  refine ⟨pack.1,pack.2.1,hx,hz,ht,hg,?_⟩
  intro y h
  have hy := pack.2.2.2 y h
  exact ⟨hy,pack.2.2.1 y.toAdd hy⟩
