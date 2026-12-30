import N9ChartOverlapPrincipalIdeal

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ChartOverlapIdealMap
    {I L : Type} [Field L] {R : Scheme.{0}} (G : R ⟶ space I L)
    [IsAffineHom G] (fs : List (grading I L 1)) (k : Fin fs.length) :
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let V : I → R.affineOpens := fun i => ⟨G ⁻¹ᵁ U L i, (affine_U L i).preimage G⟩
    let a : ∀ i, Γ(R, (V i).1) := fun i =>
      (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get k).val))
    (⨆ i, (V i).1) = ⊤ ∧
    ∀ (i j : I) (W : R.Opens) (hi : W ≤ (V i).1) (hj : W ≤ (V j).1),
      Ideal.map (R.presheaf.map (homOfLE hi).op).hom
        (Ideal.span ({a i} : Set Γ(R, (V i).1))) =
      Ideal.map (R.presheaf.map (homOfLE hj).op).hom
        (Ideal.span ({a j} : Set Γ(R, (V j).1))) := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro V a
  constructor
  · apply top_unique
    intro x _
    have hx : G x ∈ ⨆ i : I, U L i := by
      rw [cover I L]
      exact trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i j W hi hj
    obtain ⟨_, _, _, _, he⟩ := n9ChartOverlapPrincipalIdeal G i j fs k W hi hj
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    exact he.symm
