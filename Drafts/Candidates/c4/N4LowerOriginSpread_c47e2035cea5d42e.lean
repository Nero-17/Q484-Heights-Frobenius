import Q484.SingleCrystal.ChainActionArchSigma
import N4LowerSpreadActual
import N4BostOriginAll

theorem Q484.HeightFull.n4LowerOriginSpread :
    ∀ (_ : Q484.Refs25.Sources) (W : WeierstrassCurve.Affine ℤ)
    (_ : Q484.JointCrystal.entry75LatticeExistence) (_ : Q484.JointCrystal.entry75ShortUniformization)
    (sources : ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [Algebra L ℂ]
      [IsGalois L (AlgebraicClosure ℚ)],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      (∀ C : Q484.Geometry.AbelianVariety L, Q484.HeightFull.PicIdealMilne65 C) ∧
      Q484.HeightFull.N6MilneComplement L ∧Q484.HeightFull.ActionIsogenyInverse L ∧
      Q484.HeightFull.ActionRankMilneExtension L ∧
      Q484.HeightFull.N6OriginData g₂ g₃),
    ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [Algebra L ℂ]
      [IsGalois L (AlgebraicClosure ℚ)],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      Q484.HeightFull.ActualPolarCube g₂ g₃ ∧
      Q484.HeightFull.ActionComplement L ∧Q484.HeightFull.ActionIsogenyInverse L ∧
      (∀ (B : Q484.Geometry.AbelianVariety L) (R : B.points), Q484.HeightFull.ActionCDLower B R (AlgebraicClosure ℚ)) ∧
      Q484.HeightFull.ActionRankSpread L ∧
      Q484.HeightFull.PicBostData g₂ g₃ := by
  intro refs W lattice uniform sources
  apply Q484.HeightFull.n4LowerSpreadActual refs W
  intro L _ _ _
  obtain ⟨milne, complement, inverse, extend, origin⟩ := sources L
  exact ⟨milne, complement, inverse, extend,
    Q484.HeightFull.n4BostOriginAll _ _ origin lattice uniform
      Q484.JointCrystal.chainActionArchSigma⟩
