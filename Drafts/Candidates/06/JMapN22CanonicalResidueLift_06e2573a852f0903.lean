import JMapN22ResidueLabelLiftIdentity
import Q484.CrystalFull.JetLabelRestrict
import Q484.HeightComplex.VectorNatural
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Height Q484.Height.MarkedProjectionData Q484.CrystalFull
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22CanonicalResidueLift :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Height Q484.Height.MarkedProjectionData Q484.CrystalFull in
open scoped CategoryTheory.MonObj in
∀ (K F L k : Type) [Field K] [Field F] [Field L] [Field k] [Algebra K F] [Algebra K L]
  [CharZero L] [DecidableEq L] [DecidableEq k] (A : AbelianVariety K) (E : VectorExtension A)
  (σ : F →ₐ[K] L) (N : ℕ) (_ : 0 < N) (W : WeierstrassCurve L) (D : WeierstrassCurve k)
  (u : A.pointsOver L ≃+ W.toAffine.Point)
  (r : W.toAffine.Point → D.toAffine.Point)
  (a : killedBy N W.toAffine.Point ≃+ killedBy N D.toAffine.Point)
  (_ : ∀ P, (a P).val = r P.val)
  (Y : E.ambientPoints F) (_ : N • Y = 0) (_ : Y ≠ 0),
  let S := r (u (E.project _ (changePoint E σ Y)))
  let Z := pureVectorLift E N (u.symm (jetLabelPoint a S))
  N • S = 0 ∧ S ≠ 0 ∧ N • Z = 0 ∧ Z ≠ 0 ∧
    u (E.project _ Z) = jetLabelPoint a S ∧ r (u (E.project _ Z)) = S ∧
    Z = changePoint E σ Y ∧
    ∀ Z' : E.ambientPoints L, N • Z' = 0 → r (u (E.project _ Z')) = S → Z' = Z := by
  intro K F L k _ _ _ _ _ _ _ _ _ A E σ N hN W D u r a ha Y hY hn S Z
  letI : AddCommGroup (E.ambientPoints F) :=
    schemePointsGroup E.total (Over.mk (fieldSpecMap K F))
  letI : AddCommGroup (E.ambientPoints L) :=
    schemePointsGroup E.total (Over.mk (fieldSpecMap K L))
  letI : AddCommGroup (A.pointsOver L) :=
    schemePointsGroup A.variety (Over.mk (fieldSpecMap K L))
  have hσ : N • changePoint E σ Y = 0 := by
    unfold changePoint
    rw [← map_nsmul, hY, map_zero]
  have hne : changePoint E σ Y ≠ 0 := by
    letI : Algebra F L := σ.toRingHom.toAlgebra
    letI : Epi (changeArrow σ).left := fieldSpecMap_epi F L
    intro h
    apply hn
    apply restrictPoints_injective E.total (changeArrow σ)
    rw [map_zero]
    exact h
  have hp : N • u (E.project _ (changePoint E σ Y)) = 0 := by
    rw [← map_nsmul, ← map_nsmul, hσ, map_zero, map_zero]
  let P : killedBy N W.toAffine.Point := ⟨u (E.project _ (changePoint E σ Y)), hp⟩
  have hs : (a P).val = S := ha P
  have ht : N • S = 0 := by
    rw [← hs]
    exact (a P).property
  have hpoint : jetLabelPoint a S = u (E.project _ (changePoint E σ Y)) := by
    rw [jetLabelPoint_val a S ht]
    have eq : (⟨S,ht⟩ : killedBy N D.toAffine.Point) = a P := Subtype.ext hs.symm
    rw [eq, a.symm_apply_apply]
  have hZ : Z = changePoint E σ Y := by
    apply pureVectorLift_eq E hN.ne' _ _ _ hσ
    rw [hpoint, u.symm_apply_apply]
  have unique (Z' : E.ambientPoints L) (hz : N • Z' = 0)
      (hh : r (u (E.project _ Z')) = S) : Z' = changePoint E σ Y :=
    (Q484.HeightFull.n22ResidueLabelLiftIdentity K F L k A E σ N hN W D u r a ha Y Z' hY hz).mp hh
  have ns : S ≠ 0 := by
    intro h
    apply hne
    symm
    apply unique 0 (smul_zero N)
    rw [map_zero, map_zero, h]
    exact (ha 0).symm.trans (congrArg Subtype.val (map_zero a))
  refine ⟨ht, ns, hZ.symm ▸ hσ, ?_, ?_, ?_, hZ, ?_⟩
  · exact fun h => hne (hZ.symm.trans h)
  · rw [hZ]
    exact hpoint.symm
  · exact congrArg (fun X => r (u (E.project _ X))) hZ
  · intro Z' hz hh
    exact (unique Z' hz hh).trans hZ.symm
