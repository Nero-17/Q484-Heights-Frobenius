import Q484.CrystalFull.JetSectionCoords
import Q484.Crystal.AffineChart
import Q484.AddChange.BaseChange
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Crystal
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
theorem Q484.CrystalFull.n22ResiduePairCriterion :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Crystal in
open scoped CategoryTheory.MonObj in
∀ (K F L k R : Type) [Field K] [Field F] [Field L] [Field k] [CommRing R]
  [Algebra K F] [Algebra K L] [DecidableEq L] [DecidableEq k]
  (A : AbelianVariety K) (E : VectorExtension A)
  (n : ℕ) (_ : 0 < n) (Y : E.ambientPoints F) (_ : n • Y = 0) (_ : Y ≠ 0)
  (σ τ : F →ₐ[K] L) (U V : WeierstrassCurve L) (D : WeierstrassCurve k)
  (u : A.pointsOver L ≃+ U.toAffine.Point) (v : A.pointsOver L ≃+ V.toAffine.Point)
  (i : R →+* L) (_ : Function.Injective i) (ρ : R →+* k)
  (r₁ : U.toAffine.Point → D.toAffine.Point) (r : V.toAffine.Point → D.toAffine.Point)
  (_ : TracePointResidue i ρ U D r₁) (_ : TracePointResidue i ρ V D r),
  let P := u (E.project _ (changePoint E σ Y))
  let Q := v (E.project _ (changePoint E τ Y))
  r₁ P ≠ 0 → r Q ≠ 0 →
  n • P = 0 ∧ n • Q = 0 ∧
  (r₁ P = r Q ↔
    ∃ x₁ y₁ x₂ y₂ : R,
      i x₁ = affineCoords U.toAffine P false ∧ i y₁ = affineCoords U.toAffine P true ∧
      i x₂ = affineCoords V.toAffine Q false ∧ i y₂ = affineCoords V.toAffine Q true ∧
      ρ (x₁ - x₂) = 0 ∧ ρ (y₁ - y₂) = 0) := open scoped CategoryTheory.MonObj in by
  intro K F L k R _ _ _ _ _ _ _ _ _ A E n _ Y hY _ σ τ U V D u v i hi ρ r₁ r hr₁ hr P Q hp hq
  letI : AddCommGroup (E.ambientPoints F) :=
    schemePointsGroup E.total (Over.mk (fieldSpecMap K F))
  letI : AddCommGroup (E.ambientPoints L) :=
    schemePointsGroup E.total (Over.mk (fieldSpecMap K L))
  letI : AddCommGroup (A.pointsOver L) :=
    schemePointsGroup A.variety (Over.mk (fieldSpecMap K L))
  have hchange (g : F →ₐ[K] L) : n • changePoint E g Y = 0 := by
    unfold changePoint
    rw [← map_nsmul, hY, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold P
    rw [← map_nsmul, ← map_nsmul, hchange, map_zero, map_zero]
  · unfold Q
    rw [← map_nsmul, ← map_nsmul, hchange, map_zero, map_zero]
  · obtain ⟨a,b,ha,hb,ra,rb⟩ := Q484.CrystalFull.jetSection_coords i ρ U D r₁ hr₁ P hp
    obtain ⟨c,d,hc,hd,rc,rd⟩ := Q484.CrystalFull.jetSection_coords i ρ V D r hr Q hq
    constructor
    · intro h
      refine ⟨a,b,c,d,ha,hb,hc,hd,?_,?_⟩
      · rw [map_sub, ra, rc, h, sub_self]
      · rw [map_sub, rb, rd, h, sub_self]
    · rintro ⟨x,y,z,w,hx,hy,hz,hw,ex,ey⟩
      have ea := hi (hx.trans ha.symm)
      have eb := hi (hy.trans hb.symm)
      have ec := hi (hz.trans hc.symm)
      have ed := hi (hw.trans hd.symm)
      rw [ea, ec, map_sub, ra, rc] at ex
      rw [eb, ed, map_sub, rb, rd] at ey
      apply affineCoords_inj D.toAffine hp hq
      funext j
      cases j
      · exact sub_eq_zero.mp ex
      · exact sub_eq_zero.mp ey
