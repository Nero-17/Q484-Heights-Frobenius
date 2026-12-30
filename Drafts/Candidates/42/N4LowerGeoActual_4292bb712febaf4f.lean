import Q484.HeightFull.N6GeoActual
import N4LowerSameField

theorem Q484.HeightFull.n4LowerGeoActual :
    ∀ (_ : Q484.Refs25.Sources) (W : WeierstrassCurve.Affine ℤ)
    (sources : ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [Algebra L ℂ]
      [IsGalois L (AlgebraicClosure ℚ)],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      Q484.HeightFull.ActualPolarCube g₂ g₃ ∧
      Q484.HeightFull.ActionComplement L ∧Q484.HeightFull.ActionIsogenyInverse L ∧
      Q484.HeightFull.ActionRankMilneExtension L ∧Q484.HeightFull.ActionRankLocalizeInput L ∧
      Q484.HeightFull.PicBostData g₂ g₃),
    ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [Algebra L ℂ]
      [IsGalois L (AlgebraicClosure ℚ)],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      Q484.HeightFull.ActualPolarCube g₂ g₃ ∧
      Q484.HeightFull.ActionComplement L ∧Q484.HeightFull.ActionIsogenyInverse L ∧
      (∀ (B : Q484.Geometry.AbelianVariety L) (R : B.points), Q484.HeightFull.ActionCDLower B R (AlgebraicClosure ℚ)) ∧
      Q484.HeightFull.ActionRankMilneExtension L ∧Q484.HeightFull.ActionRankLimit L ∧
      Q484.HeightFull.PicBostData g₂ g₃ := by
  intro refs W sources
  apply Q484.HeightFull.n6GeoActual W
  intro L _ _ _
  obtain ⟨pic, comp, inv, ext, localize, bost⟩ := sources L
  exact ⟨pic, comp, inv, (Q484.HeightFull.n4LowerSameField refs L).1, ext, localize, bost⟩
