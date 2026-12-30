import Q484.HeightFull.MarkedTorsion
import Q484.HeightFull.VectorCubicChangeField

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Curve Q484.Height
open scoped CategoryTheory.MonObj

theorem Q484.HeightFull.n22TorsionProjectionChart :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Curve in
open scoped CategoryTheory.MonObj in
∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] [DecidableEq F]
  (A : AbelianVariety K) (E : VectorExtension A)
  (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]
  (u : A.pointsOver F ≃+ W.Point) (_ : VectorCubicRep e u)
  (N : ℕ) (_ : 0 < N) (Y : E.ambientPoints F) (_ : N • Y = 0) (_ : Y ≠ 0),
  let y := E.project (Over.mk (fieldSpecMap K F)) Y
  y ≠ 0 ∧ ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧ P.val 2 ≠ 0 ∧
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      ∀ j, P.val j = P.val 2 * pivotRatios e 2 y hy j := by
  intro K F _ _ _ _ _ A E e _ W _ u rep N hN Y hY hne y
  have hy0 : y ≠ 0 := by
    intro h
    have heq : (⟨Y,hY⟩ : killedBy N (E.ambientPoints F)) = 0 := by
      apply (markedTorsionBijective E e F N hN).1
      rw [map_zero]
      exact Subtype.ext h
    exact hne (congrArg Subtype.val heq)
  obtain ⟨P,hP,hm,hc⟩ := rep y
  have hz : P.val 2 ≠ 0 := by
    intro h
    change WeierstrassCurve.Projective.Point.toAffine W P.val = u y at hP
    rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero h] at hP
    exact hy0 (u.injective (hP.symm.trans (map_zero u).symm))
  exact ⟨hy0,P,hP,hz,hm.mp hz,hc (hm.mp hz)⟩
