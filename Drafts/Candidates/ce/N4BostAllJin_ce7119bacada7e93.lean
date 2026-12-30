import Q484.HeightFull.ActualBostTransfer
import Q484.HeightFull.ActualBostJinRigidIso

open CategoryTheory AlgebraicGeometry Q484.HeightFull Q484.Geometry Q484.Projection.ProjectiveChart
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem Q484.HeightFull.n4BostAllJin :
    ∀ {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) (jin : Q484.HeightFull.ActionJinModel (Q484.HeightFull.markedShort g₂ g₃).a₄ (Q484.HeightFull.markedShort g₂ g₃).a₆) (A : Q484.Geometry.AbelianVariety K) (_ : CategoryTheory.Iso jin.X A.variety) (E : Q484.Geometry.VectorExtension A), E.universal → E.degree = 1 → Q484.HeightFull.PicBostCurve g₂ g₃ := by
  intro K _ _ g₂ g₃ jin A i E hu hd
  intro other B e _ _
  letI := jin.group
  letI := jin.comm
  letI := jin.integral
  letI := vectorPlaneProper K
  haveI : IsProper jin.X.hom := by
    rw [← jin.overEq]
    letI := jin.closed
    infer_instance
  have normalize (C : AbelianVariety K) (j : jin.X ≅ C.variety) :
      ∃ w : jin.X ≅ C.variety, IsMonHom w.hom := by
    let p : C.variety ⟶ Over.mk (𝟙 (Spec (.of K))) :=
      Over.homMk C.variety.hom (Category.comp_id _)
    have hp (v : C.variety ⟶ C.variety) : v ≫ p = p := by
      apply Over.OverMorphism.ext
      exact Over.w v
    let z := (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ j.hom
    let shift : C.variety ≅ C.variety :=
      { hom := (p ≫ z)⁻¹ * 𝟙 _
        inv := (p ≫ z) * 𝟙 _
        hom_inv_id := by
          rw [MonObj.comp_mul, ← Category.assoc, hp, Category.comp_id, mul_inv_cancel_left]
        inv_hom_id := by
          rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hp, Category.comp_id,
            inv_mul_cancel_left] }
    let w := j ≪≫ shift
    have origin : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ w.hom = 1 := by
      have hz : z ≫ p = 𝟙 _ := by
        apply Over.OverMorphism.ext
        exact Over.w z
      change (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ j.hom ≫ ((p ≫ z)⁻¹ * 𝟙 _) = _
      rw [← Category.assoc]
      change z ≫ ((p ≫ z)⁻¹ * 𝟙 _) = _
      rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hz, Category.id_comp,
        Category.comp_id, inv_mul_cancel]
    refine ⟨w, ?_⟩
    constructor
    · rw [MonObj.one_eq_one, MonObj.one_eq_one]
      have unit (T : Over (Spec (.of K))) : (1 : T ⟶ jin.X) ≫ w.hom = 1 := by
        let a : T ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk T.hom (Category.comp_id _)
        simpa only [← Category.assoc, MonObj.comp_one] using congrArg (fun v => a ≫ v) origin
      exact unit _
    · rw [MonObj.mul_eq_mul, MonObj.mul_eq_mul, MonObj.comp_mul]
      simpa using actualBostJinRigidIso w origin (jin.X ⊗ jin.X)
        (CartesianMonoidalCategory.fst jin.X jin.X) (CartesianMonoidalCategory.snd jin.X jin.X)
  obtain ⟨_, _, _, _, a, _, _, _⟩ := actionCubicJin jin
  obtain ⟨_, _, _, _, c, _, _, _⟩ := actionCubicJin other
  obtain ⟨u, hu'⟩ := normalize A i
  obtain ⟨v, hv⟩ := normalize B (a ≪≫ c.symm ≪≫ e)
  letI : IsMonHom u.hom := hu'
  letI : IsMonHom v.hom := hv
  letI : IsMonHom (u.symm ≪≫ v).hom := show IsMonHom (u.inv ≫ v.hom) by infer_instance
  letI : IsMonHom (u.symm ≪≫ v).inv := show IsMonHom (v.inv ≫ u.hom) by infer_instance
  exact actualBostTransfer E hu hd (u.symm ≪≫ v)
