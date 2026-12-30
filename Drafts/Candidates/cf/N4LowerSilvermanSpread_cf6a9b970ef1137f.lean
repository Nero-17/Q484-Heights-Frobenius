import Q484.HeightFull.N7MilneRigidActual
import N4BostPlanePeriod
import N4LowerSpreadActual

theorem Q484.HeightFull.n4LowerSilvermanSpread :
    ∀ (_ : Q484.Refs25.Sources) (W : WeierstrassCurve.Affine ℤ)
    (_ : Q484.JointCrystal.entry75LatticeExistence) (_ : Q484.JointCrystal.entry75ShortUniformization)
    (sources : ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [Algebra L ℂ]
      [IsGalois L (AlgebraicClosure ℚ)],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      (∀ C : Q484.Geometry.AbelianVariety L, Q484.HeightFull.PicIdealMilne65 C) ∧
      Q484.HeightFull.N6MilneComplement L ∧Q484.HeightFull.ActionIsogenyInverse L ∧
      Q484.HeightFull.ActionRankMilneExtension L ∧
      (∀ ell : (Q484.HeightFull.markedShort g₂ g₃).IsElliptic, letI := ell
        ∃ jin : Q484.HeightFull.ActionJinModel (Q484.HeightFull.markedShort g₂ g₃).a₄ (Q484.HeightFull.markedShort g₂ g₃).a₆,
          Q484.HeightFull.ActionSilverman g₂ g₃ jin)),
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
  obtain ⟨milne, complement, inverse, extend, data⟩ := sources L
  refine ⟨milne, complement, inverse, extend, ?_⟩
  apply Q484.HeightFull.n4BostPlanePeriod refs _ _ lattice uniform
  intro ell
  letI := ell
  obtain ⟨jin, law⟩ := data ell
  exact Q484.HeightFull.n7MilneRigidActual _ _ jin law
