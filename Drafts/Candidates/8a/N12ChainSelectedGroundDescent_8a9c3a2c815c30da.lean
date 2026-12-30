import Q484.HeightFull.ChosenJinBaseTower
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Q484.Height Q484.Readout Q484.Geometry Q484.Division Q484.HeightFull WeierstrassCurve.Affine in
open scoped CategoryTheory.MonObj Classical in
theorem Q484.Height.chainSelectedGroundDescentN12 :
∀ {K F L : Type} [Field K] [DecidableEq K] [Field F] [DecidableEq F] [Algebra K F]
    [Field L] [DecidableEq L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    (W : WeierstrassCurve.Affine K)
    {B : Over (Spec (.of K))} [GrpObj B]
    (f : schemePoints B (Over.mk (𝟙 (Spec (.of K)))) → W.Point)
    (φ : schemePoints B (Over.mk (fieldSpecMap K F)) → Point (W.baseChange F))
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) → Point (W.baseChange L))
    (cast : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ y) =
      b (towerPoints K F L B y))
    (ground : ∀ y, b (restrictPoints B (fieldPointArrow K L) y) =
      abscissaPoint W (algebraMap K L) (f y)),
    ∀ y, φ (restrictPoints B (fieldPointArrow K F) y) =
      abscissaPoint W (algebraMap K F) (f y) := by
  intro K F L _ _ _ _ _ _ _ _ _ _ W B _ f φ b cast ground y
  have tower : towerArrow K F L ≫ fieldPointArrow K F = fieldPointArrow K L := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K F L)
  have e : towerPoints K F L B (restrictPoints B (fieldPointArrow K F) y) =
      restrictPoints B (fieldPointArrow K L) y := by
    change Additive.ofMul (towerArrow K F L ≫ fieldPointArrow K F ≫ y.toMul) =
      Additive.ofMul (fieldPointArrow K L ≫ y.toMul)
    rw [← Category.assoc,tower]
  apply Point.map_injective (W' := W) (IsScalarTower.toAlgHom K F L)
  rw [cast,e,ground]
  exact (Point.map_baseChange (W' := W) (IsScalarTower.toAlgHom K F L) (f y)).symm
