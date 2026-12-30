import Q484.Katz.Entry77GridSlopeXY
import Q484.HeightFull.ChosenTowerCoordRigid
open Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
theorem Q484.HeightFull.n22CenterCoordinateOrder :
open Q484.Height.MarkedProjection Q484.Main Q484.AddGraph Q484.Local Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Height Q484.AddSection Q484.AddChange Q484.Geometry Q484.Projection.ProjectiveChart CategoryTheory AlgebraicGeometry in
open scoped CategoryTheory.MonObj Classical in
∀ (L F K R : Type) [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    [Field K] [DecidableEq K] [CharZero K] [Field R] [DecidableEq R]
    (A : AbelianVariety L) (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    (N : ℕ) [NeZero N] (τ : F →ₐ[L] ℂ) (k : Fin E.degree)
    (_ : E.degree = 1) (_ : c ≠ 0) (_ : ∀ i, s i ≫ E.projection = standardMap A e i)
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
          .some (φ x) (φ y) h)),
    ∀ P : killedBy N (E.ambientPoints F), P ≠ 0 →
      let T := (π P).val
      let x := affineCoords W.toAffine (jetLabelPoint f T) false
      let y := affineCoords W.toAffine (jetLabelPoint f T) true
      let z := chosenTowerCoord E e s c k P
      ![φ (z 1),φ (z 2),φ (z 0)] = ![x+W.b₂/12,2*y+W.a₁*x+W.a₃,b T] := by
  intro L F K R _ _ _ _ _ _ _ _ _ _ A E e _ s c g₂ data N _ τ k deg hc hs φ D W f π card b law H _ _ h1 h2 h3 h4 h6 matched P hp
  let coord := fun Q : killedBy N (E.ambientPoints F) =>
    if Q = 0 then (0 : Fin 3 → K) else fun j => φ (chosenTowerCoord E e s c k Q j)
  have eq := chosenTowerCoordRigid D W f π coord card b law (by simp [coord])
    (by
      intro Q hQ
      simpa only [coord,if_neg hQ] using
        Q484.Katz.entry77GridSlopeXY E e s c k φ W H h1 h2 h3 h4 h6 Q (jetLabelPoint f (π Q).val) (matched Q hQ))
    (by
      intro Q T hQ hT hQT
      simp only [coord,if_neg hQ,if_neg hT,if_neg hQT]
      intro ne
      have h := chosenTowerCoordSlope E e s c g₂ data τ k deg hc hs Q T hQ hT hQT
        (fun h => ne (congrArg φ h))
      simpa only [map_add,map_sub,map_mul,map_div₀,map_ofNat] using congrArg φ h) P
  have nt : (π P).val ≠ 0 := fun h =>
    hp (π.injective ((Subtype.ext h : π P = 0).trans (map_zero π).symm))
  simp only [coord,if_neg hp,psiManyCoord,if_neg nt] at eq
  funext j
  fin_cases j
  · exact congrFun eq 1
  · exact congrFun eq 2
  · exact congrFun eq 0
