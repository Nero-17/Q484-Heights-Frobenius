import Q484.HeightComplex.VectorNatural
import Q484.CrystalFull.JetSectionLabel
import Q484.AddChange.BaseChange

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Height
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22ResidueLabelLiftIdentity :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Height in
open scoped CategoryTheory.MonObj in
∀ (K F L k : Type) [Field K] [Field F] [Field L] [Field k] [Algebra K F] [Algebra K L]
  [CharZero L] [DecidableEq L] [DecidableEq k] (A : AbelianVariety K) (E : VectorExtension A)
  (φ : F →ₐ[K] L) (N : ℕ) (_ : 0 < N) (W : WeierstrassCurve L) (D : WeierstrassCurve k)
  (u : A.pointsOver L ≃+ W.toAffine.Point)
  (r : W.toAffine.Point → D.toAffine.Point)
  (e : killedBy N W.toAffine.Point ≃+ killedBy N D.toAffine.Point)
  (_ : ∀ P, (e P).val = r P.val)
  (Y : E.ambientPoints F) (T : E.ambientPoints L)
  (_ : N • Y = 0) (_ : N • T = 0),
  r (u (E.project _ T)) = r (u (E.project _ (changePoint E φ Y))) ↔ T = changePoint E φ Y := open scoped CategoryTheory.MonObj in by
  intro K F L k _ _ _ _ _ _ _ _ _ A E φ N hN W D u r e he Y T hY hT
  letI : AddCommGroup (E.ambientPoints F) :=
    schemePointsGroup E.total (Over.mk (fieldSpecMap K F))
  letI : AddCommGroup (E.ambientPoints L) :=
    schemePointsGroup E.total (Over.mk (fieldSpecMap K L))
  letI : AddCommGroup (A.pointsOver L) :=
    schemePointsGroup A.variety (Over.mk (fieldSpecMap K L))
  constructor
  · intro h
    have hφ : N • changePoint E φ Y = 0 := by
      unfold changePoint
      rw [← map_nsmul, hY, map_zero]
    have hp (Z : E.ambientPoints L) (hz : N • Z = 0) :
        N • u (E.project _ Z) = 0 := by
      rw [← map_nsmul, ← map_nsmul, hz, map_zero, map_zero]
    have eq : e ⟨u (E.project _ T), hp T hT⟩ =
        e ⟨u (E.project _ (changePoint E φ Y)), hp _ hφ⟩ := by
      apply Subtype.ext
      exact (he ⟨u (E.project _ T), hp T hT⟩).trans
        (h.trans (he ⟨u (E.project _ (changePoint E φ Y)), hp _ hφ⟩).symm)
    apply Q484.Height.MarkedProjectionData.vectorLiftUnique E hN.ne' T (changePoint E φ Y)
    · apply u.injective
      exact congrArg Subtype.val (e.injective eq)
    · exact hT.trans hφ.symm
  · intro h
    rw [h]
