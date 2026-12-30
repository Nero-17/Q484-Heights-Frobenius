import Q484.HeightFull.ActualBostPlaneDimensionN7
import Q484.HeightFull.N6DenseShortOrigin
import N4BostGeometricDimension
import N4BostGeometricPull

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Curve Q484.Height
open Q484.AddChange Q484.AddGraph Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000

theorem n4BostShortComparison :
    ∀ (_ : Q484.Refs25.Sources) {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (g₂ g₃ : K) [(Q484.HeightFull.markedShort g₂ g₃).IsElliptic],
    Q484.HeightFull.N6MilnePlaneSource g₂ g₃ →
    let a := (Q484.HeightFull.markedShort g₂ g₃).a₄
    let b := (Q484.HeightFull.markedShort g₂ g₃).a₆
    ∀ [CategoryTheory.GrpObj (Q484.HeightFull.vectorCubic a b)]
      [CategoryTheory.IsCommMonObj (Q484.HeightFull.vectorCubic a b)]
      [AlgebraicGeometry.Smooth (Q484.HeightFull.vectorCubic a b).hom]
      [AlgebraicGeometry.GeometricallyConnected (Q484.HeightFull.vectorCubic a b).hom],
      let A := Q484.HeightFull.vectorCubicAbelianClassical a b (Q484.HeightFull.vectorCubicConnected a b)
      (CategoryTheory.CategoryStruct.comp A.origin.left (Q484.HeightFull.vectorCubicEmbedding a b))
        (⊥ : PrimeSpectrum K) ∉ Q484.Projection.ProjectiveChart.U K (2 : Fin 3) →
      ∀ E : Q484.Geometry.VectorExtension A, E.degree = 1 →
        Q484.HeightFull.actualBostLineComparison E (AlgebraicClosure K) := by
  intro refs K _ _ _ g₂ g₃ _ plane a b grp comm sm conn A org
  let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding a b
  letI : IsClosedImmersion e := (vectorCubicClosed a b).1
  obtain ⟨jin,ho,law,_⟩ := n6OriginJinArch g₂ g₃ plane
  have underlying : ∃ k : jin.X ≅ A.variety, k.hom.left ≫ e = jin.i := by
    obtain ⟨_,_,_,_,k,_,_,hk⟩ := actionCubicJin jin
    exact ⟨k,hk⟩
  obtain ⟨k,hk⟩ := underlying
  have hi : k.inv.left ≫ jin.i = e := by
    rw [← hk, ← Category.assoc]
    change (k.inv ≫ k.hom).left ≫ e = e
    rw [k.inv_hom_id]
    exact Category.id_comp _
  have unit := n6SameUnitEnd (A:=A) g₂ g₃ e (vectorCubicClosed a b).2.1
    (vectorCubicClosed a b).2.2.1 org jin ho k.symm hi
  have unit' : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ k.hom = 1 := by
    change (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) ≫ k.inv = 1 at unit
    rw [← unit, Category.assoc, k.inv_hom_id, Category.comp_id]
  letI := vectorPlaneProper K
  haveI : IsProper jin.X.hom := by
    rw [← jin.overEq]
    letI := jin.closed
    infer_instance
  letI := jin.integral
  haveI hom : IsMonHom k.hom := by
    apply isMonHom_of_additive
    intro T x y
    exact actualBostJinIsoAxes k unit' actualRigidAxes T x.toMul y.toMul
  have dim := actualBostJinDimensionN7 g₂ g₃ jin law (algebraMap K ℂ) k hom (by infer_instance) hk
  obtain ⟨G,hu,hd⟩ := n4BostGeometricDimension refs A dim
  exact n4BostGeometricPull (L := AlgebraicClosure K) A G hu hd

end Q484.HeightFull
