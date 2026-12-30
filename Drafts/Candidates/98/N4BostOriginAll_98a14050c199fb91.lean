import Q484.HeightFull.N6OriginData
import Q484.HeightFull.RankStopActualBostPeriod
import N4BostAllJin
open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency true
open Q484.Height Q484.JointCrystal Q484.Curve
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option synthInstance.maxHeartbeats 350000

theorem n4BostOriginAll :
    ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K), Q484.HeightFull.N6OriginData g₂ g₃ → Q484.JointCrystal.entry75LatticeExistence → Q484.JointCrystal.entry75ShortUniformization → Q484.HeightFull.ActionArchSigma → Q484.HeightFull.PicBostData g₂ g₃ := by
  intro K _ _ _ g₂ g₃ data lattice uniform sigma hEll
  letI := hEll
  obtain ⟨plane, atlas⟩ := data hEll
  refine ⟨plane, ?_⟩
  obtain ⟨jin,origin,formula⟩ := plane
  obtain ⟨g,c,s,h,i,ih,ii,hi⟩ := actionCubicJin jin
  let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
  let e : A.variety.left ⟶ space (Fin 3) K := (vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
  letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
  have org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)).left ≫ (vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) := by
    unfold ActionJinOrigin at origin
    rw [← hi, ← Category.assoc] at origin
    have eq : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X).left ≫ i.hom.left =
        (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)).left :=
      congrArg (fun f : Over.mk (𝟙 (Spec (.of K))) ⟶ (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) => f.left)
        (show (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ i.hom = 1 by rw [MonObj.one_comp])
    rw [eq] at origin
    exact origin
  obtain ⟨E,hu,hd⟩ := actualBostCubicAnalytic (A:=A) e (AlgebraicClosure K) g₂ g₃ lattice uniform sigma
    (vectorCubicClosed _ _).2.1 (vectorCubicClosed _ _).2.2.1 (@atlas g c s h org)
  exact Q484.HeightFull.n4BostAllJin g₂ g₃ jin A i E hu hd

end Q484.HeightFull
