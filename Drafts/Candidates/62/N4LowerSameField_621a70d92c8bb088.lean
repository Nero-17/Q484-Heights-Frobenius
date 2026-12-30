import Q484.Refs25.Assemble

theorem Q484.HeightFull.n4LowerSameField :
    ∀ (_ : Q484.Refs25.Sources) (L₀ : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L₀] [IsGalois L₀ (AlgebraicClosure ℚ)], (∀ (B : Q484.Geometry.AbelianVariety L₀) (R : B.points), Q484.HeightFull.ActionCDLower B R (AlgebraicClosure ℚ)) ∧ (∀ (B : Q484.Geometry.AbelianVariety L₀) (R : B.points), Q484.Readout.CD17 B R (AlgebraicClosure ℚ)) := by
  intro sources L₀ _ _
  letI : IsAlgClosure L₀ (AlgebraicClosure ℚ) := ⟨inferInstance, inferInstance⟩
  have lower : ∀ (B : Q484.Geometry.AbelianVariety L₀) (R : B.points),
      Q484.HeightFull.ActionCDLower B R (AlgebraicClosure ℚ) :=
    fun B R => sources.division (K := L₀) (AlgebraicClosure ℚ) B R
  exact ⟨lower, fun B R =>
    Q484.HeightFull.actionCDDivision B R (AlgebraicClosure ℚ) (lower B R)⟩
