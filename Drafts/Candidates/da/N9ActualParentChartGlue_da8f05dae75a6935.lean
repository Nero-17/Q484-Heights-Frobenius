import N9AffineIdealGlue
import N9ChartOverlapIdealMap

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ActualParentChartGlue
    {I L : Type} [Finite I] [Field L] {R B : Scheme.{0}}
    (π : B ⟶ Spec (CommRingCat.of L)) [IsSeparated π]
    (j : R ⟶ B) [IsClosedImmersion j] (μ : B ⟶ B) (e : B ⟶ space I L)
    [IsAffineHom (j ≫ μ ≫ e)] (fs : List (grading I L 1)) (k : Fin fs.length) :
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let G := j ≫ μ ≫ e
    let V : I → R.affineOpens := fun i => ⟨G ⁻¹ᵁ U L i, (affine_U L i).preimage G⟩
    let a : ∀ i, Γ(R, (V i).1) := fun i =>
      (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get k).val))
    ∃! J : R.IdealSheafData, ∀ i, J.ideal (V i) = Ideal.span ({a i} : Set Γ(R, (V i).1)) := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  letI : QuasiSeparatedSpace R := quasiSeparatedSpace_of_quasiSeparated (j ≫ π)
  intro G V a
  obtain ⟨hc, ho⟩ := Q484.Local.n9ChartOverlapIdealMap G fs k
  exact Q484.Local.n9AffineIdealGlue V a hc ho
