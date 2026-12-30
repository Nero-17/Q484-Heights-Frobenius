import Q484.HeightFull.N7SelectedPeriodReal
import Q484.HeightFull.RankStopActualBostPeriod
import Q484.Spread.GroupExtension
import Q484.HeightFull.H23FactorGeom
import Q484.SingleCrystal.ChainActionArchSigma
import Q484.HeightFull.N6MilnePlaneSource
import N4BostGeometricDimension
import N4BostAllJin

open CategoryTheory AlgebraicGeometry Q484.HeightFull Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem Q484.HeightFull.n4BostPlanePeriod :
    ∀ (_ : Q484.Refs25.Sources) {K : Type} [Field K] [NumberField K] (g₂ g₃ : K),
    Q484.JointCrystal.entry75LatticeExistence →
    Q484.JointCrystal.entry75ShortUniformization →
    (∀ ell : (Q484.HeightFull.markedShort g₂ g₃).IsElliptic, letI := ell
      Q484.HeightFull.N6MilnePlaneSource g₂ g₃) →
    Q484.HeightFull.PicBostData g₂ g₃ := by
  intro refs K _ _ g₂ g₃ lattice uniform source
  intro ell
  letI := ell
  refine ⟨n6MilnePlaneSource g₂ g₃ (source ell), ?_⟩
  obtain ⟨jin, formula⟩ := source ell
  letI := jin.group
  letI := jin.comm
  obtain ⟨A, i, _, _, dim, period⟩ := n7SelectedPeriodReal g₂ g₃ jin
    (actualPolarJinLawN7 g₂ g₃ jin formula) lattice uniform Q484.JointCrystal.chainActionArchSigma
  haveI : AlgebraicGeometry.IsIntegral A.variety.left := Q484.Projection.abelian_integral A
  obtain ⟨G, hu, hd⟩ := n4BostGeometricDimension refs A dim
  have ident (F : VectorExtension A) :
      IsMonHom (𝟙 (ambientBase F.total (AlgebraicClosure K))) := by infer_instance
  obtain ⟨q, unique⟩ := h23FactorGeom G hu
    (fun F => Q484.Spread.baseChangeExtension (AlgebraicClosure K) F)
    (fun _ => Iso.refl _) ident ident (fun _ => Category.id_comp _)
  obtain ⟨E, degree, universal⟩ := period (AlgebraicClosure K) G hd q unique
  exact n4BostAllJin g₂ g₃ jin A i E universal degree
