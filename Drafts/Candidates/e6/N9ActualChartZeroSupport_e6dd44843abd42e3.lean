import N9FullChartCutSpectrum

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ActualChartZeroSupport
    {I L : Type} [Field L] {R B : Scheme.{0}}
    (j : R ⟶ B) (μ : B ⟶ B) (e : B ⟶ space I L)
    [IsAffineHom (j ≫ μ ≫ e)]
    (fs : List (grading I L 1)) (k : Fin fs.length) (J : R.IdealSheafData) :
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let F := μ ≫ e
    let G := j ≫ F
    let V : I → R.affineOpens := fun i => ⟨G ⁻¹ᵁ U L i, (affine_U L i).preimage G⟩
    let a : ∀ i, Γ(R, (V i).1) := fun i =>
      (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get k).val))
    let cut := Set.preimage F (↑(Proj.basicOpen (grading I L) (fs.get k).val) : Set (space I L))ᶜ
    (∀ i, J.ideal (V i) = Ideal.span ({a i} : Set Γ(R, (V i).1))) →
    (J.support : Set R) = Set.preimage j cut ∧
      Set.range J.subschemeι = Set.preimage j cut := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro F G V a cut ha
  have hs : (J.support : Set R) = Set.preimage j cut := by
    ext y
    have hy : G y ∈ ⨆ i : I, U L i := by
      rw [cover I L]
      exact trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    have hv : y ∈ (V i).1 := hi
    have he := (Q484.Local.n9FullChartCutSpectrum j μ e fs k i
      (Set.range j) Set.Subset.rfl (V i).2).1 y hv
    change y ∈ J.support ↔ j y ∈ cut
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V i) hv, ha i,
      Scheme.zeroLocus_span]
    exact he.symm.trans (and_iff_right (show j y ∈ Set.range j from ⟨y, rfl⟩))
  exact ⟨hs, J.range_subschemeι.trans hs⟩
