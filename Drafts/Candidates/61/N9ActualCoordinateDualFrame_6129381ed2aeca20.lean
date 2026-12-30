import N9ChartOverlapPrincipalIdeal
import N9RegularIdealDualChart
import N9ActualChartCoordinateFrame

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ActualCoordinateDualFrame
    {I L : Type} [Field L] {R : Scheme.{0}} (G : R ⟶ space I L)
    (i j : I) (fs : List (grading I L 1)) (k : Fin fs.length)
    (W : R.Opens) (hi : W ≤ G ⁻¹ᵁ U L i) (hj : W ≤ G ⁻¹ᵁ U L j) :
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let res := fun (t : I) (h : W ≤ G ⁻¹ᵁ U L t) (s : Γ(space I L, U L t)) =>
      (R.presheaf.map (homOfLE h).op).hom ((G.app (U L t)).hom s)
    let a := res i hi (chartEquiv L i (specialize L i (fs.get k).val))
    let b := res j hj (chartEquiv L j (specialize L j (fs.get k).val))
    Function.Injective (fun r : Γ(R, W) => r * a) →
    let J := Ideal.span ({a} : Set Γ(R, W))
    ∃ ei ej : ↥J →ₗ[Γ(R, W)] Γ(R, W),
      ej = res i hi (chartEquiv L i (specialize L i (MvPolynomial.X j))) • ei ∧
      ei = res j hj (chartEquiv L j (specialize L j (MvPolynomial.X i))) • ej ∧
      J.subtype = a • ei ∧ J.subtype = b • ej ∧
      (∀ φ : ↥J →ₗ[Γ(R, W)] Γ(R, W), ∃ r : Γ(R, W), φ = r • ei) := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro res a b ha J
  obtain ⟨v,hv,hinv,hb,_⟩ := n9ChartOverlapPrincipalIdeal G i j fs k W hi hj
  obtain ⟨ei,ej,_,_,_,he,hai,hbj,hdual⟩ := n9RegularIdealDualChart a b v ha hb
  have hc : res i hi (chartEquiv L i (specialize L i (MvPolynomial.X j))) =
      (↑(v⁻¹) : Γ(R, W)) :=
    ((n9ActualChartCoordinateFrame G i W hi).1 j).trans hinv.symm
  have hd : res j hj (chartEquiv L j (specialize L j (MvPolynomial.X i))) =
      (v : Γ(R, W)) :=
    ((n9ActualChartCoordinateFrame G j W hj).1 i).trans hv.symm
  refine ⟨ei, ej, ?_, ?_, hai, hbj, fun φ => ⟨_, (hdual φ).1⟩⟩
  · rw [hc]
    exact he
  · rw [hd, he, smul_smul, Units.mul_inv, one_smul]
