import JMapN22RigidIntegralReadout
import JMapN22CenterCoordinateOrder
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.HeightFull Q484.AddSection Q484.AddGraph Q484.Local Q484.Main Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22RigidCenterConstant :
open Q484.Height.MarkedProjection Q484.Main Q484.AddGraph Q484.Local Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Height Q484.AddSection Q484.AddChange Q484.Geometry Q484.Projection.ProjectiveChart CategoryTheory AlgebraicGeometry in
open scoped CategoryTheory.MonObj Classical in
∀ (L F K R : Type) [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    [Field K] [DecidableEq K] [CharZero K] [Field R] [DecidableEq R]
    (A : AbelianVariety L) (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (a : Fin E.degree → L) (k : Fin E.degree) (g₂ : L) (data : MarkedArchClassical E e s (a k) g₂)
    (N : ℕ) [NeZero N] (τ : F →ₐ[L] ℂ)
    (_ : E.degree = 1) (_ : a k ≠ 0) (_ : ∀ i, s i ≫ E.projection = standardMap A e i)
    (φ : F →+* K) (D : WeierstrassCurve R) (W : WeierstrassCurve K)
    (f : killedBy N W.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (π : killedBy N (E.ambientPoints F) ≃+ killedBy N D.toAffine.Point)
    (_ : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (b : D.toAffine.Point → K) (_ : JetModelSlopeLaw D W f b)
    (H : WeierstrassCurve.Affine K) [W.IsElliptic] [H.IsElliptic]
    (h1 : H.a₁ = 0) (h2 : H.a₂ = 0) (h3 : H.a₃ = 0)
    (h4 : H.a₄ = -W.c₄/48) (h6 : H.a₆ = -W.c₆/864)
    (_ : ∀ P : killedBy N (E.ambientPoints F), P ≠ 0 →
      ∃ x y : F,
        (∃ hy : (E.project _ P.val).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (E.project _ P.val) hy = ![x,y,1]) ∧
        (∃ h, gridModelEquiv W.toAffine H h1 h2 h3 h4 h6 (jetLabelPoint f (π P).val) =
          .some (φ x) (φ y) h))
    (_ : VectorArchReadout e E s a k),
    let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U L 2)
    ∃ b₀ : Γ(E.total.left,V),
      ∀ P : killedBy N (E.ambientPoints F), P ≠ 0 →
      ∀ hy : (E.project _ P.val).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      ∀ d : K, d = b (π P).val - W.a₁ / 2 →
      let z := chosenTowerCoord E e s (a k) k P
      ambientEval V P.val.toMul hy b₀ = z 0 ∧
      φ (ambientEval V P.val.toMul hy b₀) = d + W.a₁ / 2 ∧
      P.val = sectionValueAt E e s 2 (E.project _ P.val) hy +
        E.ambientKernel F (fun j => algebraMap L F (a j) * z 0) := by
  intro L F K R _ _ _ _ _ _ _ _ _ _ A E e _ s a k g₂ data N _ τ deg hc hs φ D W f π card b law H _ _ h1 h2 h3 h4 h6 matched readout V
  obtain ⟨b₀, alg, _⟩ := n22RigidIntegralReadout L A E e s hs a k hc readout
  refine ⟨b₀, ?_⟩
  intro P hp hy d hd z
  have ha := alg F P.val hy
  have hz : ambientEval V P.val.toMul hy b₀ = z 0 := by
    dsimp only [z, chosenTowerCoord]
    rw [dif_pos hy]
    exact ha.1
  refine ⟨hz, ?_, ?_⟩
  · have h := n22CenterCoordinateOrder L F K R A E e s (a k) g₂ data N τ k deg hc hs
      φ D W f π card b law H h1 h2 h3 h4 h6 matched P hp
    rw [hz, hd, sub_add_cancel]
    exact congrFun h 2
  · rw [← hz]
    exact ha.2
