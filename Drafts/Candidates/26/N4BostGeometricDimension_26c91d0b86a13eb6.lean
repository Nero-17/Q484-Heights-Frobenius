import Q484.HeightFull.ActualBostGeomBaseN7
import Q484.Local.LieBaseDimension
import Q484.HeightFull.VectorCubicBost
import Q484.Refs25.Assemble

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.TangentBase Q484.HeightFull
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem Q484.HeightFull.n4BostGeometricDimension :
    ∀ (_ : Q484.Refs25.Sources) {K : Type} [Field K] [NumberField K] (A : Q484.Geometry.AbelianVariety K), Module.finrank K (Q484.Geometry.lieSpace A.variety A.origin) = 1 → ∃ G : Q484.Geometry.VectorExtension (Q484.HeightFull.actualBostGeomBaseN7 A (AlgebraicClosure K)), G.universal ∧ G.degree = 1 := by
  intro sources K _ _ A hdim
  have hunit : baseOrigin (AlgebraicClosure K) A.origin = 1 := by
    have h : fieldPointArrow K (AlgebraicClosure K) ≫ A.origin = 1 :=
      MonObj.comp_one (M := A.variety) (fieldPointArrow K (AlgebraicClosure K))
    unfold baseOrigin
    rw [h]
    have hm := ambientBasePoint_mul (A := A.variety) (L := AlgebraicClosure K) 1 1
    rw [one_mul] at hm
    exact mul_left_cancel (hm.symm.trans (mul_one _).symm)
  have hd := (Q484.Local.lieAlgebraicClosureDimension A).trans hdim
  rw [hunit] at hd
  letI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  exact vectorCubicBost (sources.dimension (actualBostGeomBaseN7 A (AlgebraicClosure K))) hd
