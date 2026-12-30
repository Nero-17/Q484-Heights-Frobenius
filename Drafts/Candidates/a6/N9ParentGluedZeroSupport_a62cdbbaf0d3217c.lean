import N9ActualParentChartGlue
import N9ActualChartZeroSupport

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ParentGluedZeroSupport
    {I L : Type} [Finite I] [Field L] {R B : Scheme.{0}}
    (π : B ⟶ Spec (CommRingCat.of L)) [IsSeparated π]
    (j : R ⟶ B) [IsClosedImmersion j] (μ : B ⟶ B) (e : B ⟶ space I L)
    [IsAffineHom (j ≫ μ ≫ e)] (fs : List (grading I L 1)) (k : Fin fs.length) :
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let F := μ ≫ e
    let G := j ≫ F
    let V : I → R.affineOpens := fun i => ⟨G ⁻¹ᵁ U L i, (affine_U L i).preimage G⟩
    let a : ∀ i, Γ(R, (V i).1) := fun i =>
      (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get k).val))
    let cut := Set.preimage F (↑(Proj.basicOpen (grading I L) (fs.get k).val) : Set (space I L))ᶜ
    ∃! J : R.IdealSheafData,
      (∀ i, J.ideal (V i) = Ideal.span ({a i} : Set Γ(R, (V i).1))) ∧
      (J.support : Set R) = Set.preimage j cut ∧
      Set.range J.subschemeι = Set.preimage j cut := by
  obtain ⟨J,hJ,hunique⟩ := Q484.Local.n9ActualParentChartGlue π j μ e fs k
  exact ⟨J, ⟨hJ, Q484.Local.n9ActualChartZeroSupport j μ e fs k J hJ⟩,
    fun J' h => hunique J' h.1⟩
