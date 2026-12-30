import Q484.SignedFull.SingleTowerBasis83
import Q484.HeightComplex.PointManyGrid
open Q484 Q484.Height
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed Q484.Division
open scoped Classical
open Q484.Crystal Q484.Signed.Direct Q484.Readout
open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.MovingCompare
open scoped CategoryTheory.MonObj
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
theorem Q484.Signed.Direct.singlePulledManyCoordinateN12 :
∀ {I K F : Type} [LinearOrder I] [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [Fintype I] {d N : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (ix : Fin d ≃ Col I (PairIndex I)) {E : Type} [AddCommGroup E]
    [DecidableEq F] [Algebra K ℂ] [Algebra F ℂ] (M : ManyNodeVectorModel K)
    (W : WeierstrassCurve.Affine K)
    (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (a' b' : K) (image : Set.range M.e = ↑(vectorCubicSet a' b'))
    (pv : E →+ (I → M.E.ambientPoints F))
    (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (root : ZMod N → F)
    (base : E → I → M.A.pointsOver F) (marks : I → M.A.points)
    (mark : ∀ i : I, upperMarks i → M.A.pointsOver F)
    (markEq : ∀ i j, mark i j = restrictPoints M.A.variety (fieldPointArrow K F) (marks j.val))
    (tor : ZMod N → E → (Fin 2 → M.A.pointsOver F) → (Fin 2 → M.A.pointsOver F) →
        ∀ i, Labels (upperMarks (I:=I)) i → F),
    ∀ {d₁ : ℕ} (single : Fin d₁ ≃ SingleCol I (PairIndex I))
      (y₁ : Fin d₁ → ZMod N),
    let y := y₁ ∘ (single.symm ∘ collapseCol ∘ ix)
    let c₀ := fun i => (gridAffineX W (φ (restrictPoints M.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M M β β pv
    let gen := chosenGeneratorPoint ix (chosenTowerLabel M.E M.e β) (chosenTowerCoord M.E M.e M.s M.c M.k) root (Multiplicative.ofAdd y)
    let ok := manyNodeDoubleRows P₀ Q hQ basis β β ix (manyNodeDoubleGood base mark) y
    let u := manyNodeDoubleRows P₀ Q hQ basis β β ix (rawWindowMoving W base φ vec) y
    let τ := manyNodeDoubleRows P₀ Q hQ basis β β ix (rawWindowTorus W mark φ tor) y
    let v := manyNodeDoubleRows P₀ Q hQ basis β β ix (manyNodeDoublePhysical W W base mark φ φ vec tor) y
    ∀ (σ : F →+* ℂ) (Z : FrameForms (Labels (upperMarks (I:=I))) d)
      (charts : (I ⊕ (Bool × Fin 2)) → EllipticChart (Labels (upperMarks (I:=I))))
      (p : Fin d → ℂ), ok → GridManyValues σ v Z charts p →
    ∀ j : Unit × P (Labels (upperMarks (I:=I))),
      σ (MvPolynomial.aeval (rawPsiPoint gen c₀ (fun j : PairIndex I => j.val.1) (fun j => j.val.2) u τ)
        (chosenTowerVar (I:=I) (F:=F) j)) = σ (ratio (point ok v) j) ∧
      σ (ratio (point ok v) j) = Z.manyChart charts p j := by
  intro I K F _ _ _ _ _ _ _ d N _ _ _ ix E _ _ _ _ M W φ inj compat a' b' image pv
    P₀ Q hQ basis β root base marks mark markEq tor d₁ single y₁ y c₀ vec gen ok u τ v σ Z charts p ho H j
  refine ⟨congrArg σ ?_, affine_map σ v (Z.manyValues charts p)
    ((valid ok v).mpr ho) H.scalar H.second H.wp H.wp' H.mark H.torus j⟩
  unfold gen
  rw [psiTowerPointMatch M β W φ inj compat a' b' image ix root]
  have hc : ∀ i : I, ∀ (l : upperMarks i), gridAffineX W (φ (mark i l)) = (c₀ l.val)⁻¹ := by
    intro i l
    rw [markEq]
    exact (inv_inv _).symm
  let w := curveModelDecode N P₀ Q hQ basis β β (y ∘ ix.symm)
  exact chosenTowerWindow W W base mark φ φ vec tor c₀ hc (y (ix.symm .scalar))
    (curveModelMarked N P₀ w.1) (fun l => (w.2.1 l).val) (fun l => (w.2.2 l).val)
    (chosenManyGeneratorPoint ix (rawWindowBasis M M β β)
      (rawWindowCoord M M β β W W φ φ) root (Multiplicative.ofAdd y))
    rfl (fun _ _ => rfl) (fun _ _ => rfl) ho j
