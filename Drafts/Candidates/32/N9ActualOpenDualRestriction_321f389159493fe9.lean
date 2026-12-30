import N9ActualChartKernelGenerator
import N9RegularIdealDualChart
import N9ChartOverlapPrincipalIdeal

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Local

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem n9ActualOpenDualRestriction
    {I L : Type} [Field L] {R B : Scheme.{0}} [AlgebraicGeometry.IsIntegral R]
    (j : R ⟶ B) [IsClosedImmersion j] (μ : B ⟶ B) (e : B ⟶ space I L)
    [IsAffineHom (j ≫ μ ≫ e)] (fs : List (grading I L 1)) (k : Fin fs.length)
    (p : B) (hrange : Set.range j = closure ({p} : Set B)) (J : R.IdealSheafData) :
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let F := μ ≫ e
    let G := j ≫ F
    let V : I → R.affineOpens := fun i => ⟨G ⁻¹ᵁ U L i, (affine_U L i).preimage G⟩
    let a : ∀ i, Γ(R, (V i).1) := fun i =>
      (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get k).val))
    let cut := Set.preimage F (↑(Proj.basicOpen (grading I L) (fs.get k).val) : Set (space I L))ᶜ
    ¬ closure ({p} : Set B) ⊆ cut →
    (∀ i, J.ideal (V i) = Ideal.span ({a i} : Set Γ(R, (V i).1))) →
    ∀ (i t : I) (W : R.Opens) (hi : W ≤ (V i).1) (ht : W ≤ (V t).1),
      let A := ↥(Γ(R, W))
      let b : A := (R.presheaf.map (homOfLE hi).op).hom (a i)
      let c : A := (R.presheaf.map (homOfLE ht).op).hom (a t)
      Function.Injective (fun r : A => r * b) ∧
      Ideal.map (R.presheaf.map (homOfLE hi).op).hom (J.ideal (V i)) = Ideal.span ({b} : Set A) ∧ Ideal.map (R.presheaf.map (homOfLE ht).op).hom (J.ideal (V t)) = Ideal.span ({c} : Set A) ∧
      ∃ (v : Aˣ) (ei et : ↥(Ideal.map (R.presheaf.map (homOfLE hi).op).hom (J.ideal (V i))) →ₗ[A] A),
        (v : A) = (R.presheaf.map (homOfLE ht).op).hom
          ((G.app (U L t)).hom (sectionEquiv L t (ratio L t i))) ∧
        c = (v : A) * b ∧ et = (↑(v⁻¹) : A) • ei ∧
        (Ideal.map (R.presheaf.map (homOfLE hi).op).hom (J.ideal (V i))).subtype = b • ei ∧ (Ideal.map (R.presheaf.map (homOfLE hi).op).hom (J.ideal (V i))).subtype = c • et := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro F G V a cut hav ha i t W hi ht A b c
  have reg := (n9ActualChartKernelGenerator j μ e fs k p hrange J hav ha).2.1
  have hb : Function.Injective (fun r : A => r * b) := by
    intro r s hrs
    apply TopCat.Presheaf.section_ext R.sheaf W
    intro x hx
    have h := congrArg (R.presheaf.germ W x hx).hom hrs
    change (R.presheaf.germ W x hx).hom (r * b) =
      (R.presheaf.germ W x hx).hom (s * b) at h
    rw [map_mul, map_mul] at h
    have he : (R.presheaf.germ W x hx).hom b =
        (R.presheaf.germ (V i).1 x (hi hx)).hom (a i) :=
      R.presheaf.germ_res_apply (homOfLE hi) x hx (a i)
    rw [he] at h
    exact (reg i x (hi hx)).2 h
  have hk : Ideal.map (R.presheaf.map (homOfLE hi).op).hom (J.ideal (V i)) = Ideal.span ({b} : Set A) := by
    rw [ha i, Ideal.map_span, Set.image_singleton]
    <;> rfl
  obtain ⟨v, hv, _, hc, heq⟩ := n9ChartOverlapPrincipalIdeal G i t fs k W hi ht
  have hkt : Ideal.map (R.presheaf.map (homOfLE ht).op).hom (J.ideal (V t)) =
      Ideal.span ({c} : Set A) := by
    rw [ha t, Ideal.map_span, Set.image_singleton]
    <;> rfl
  refine ⟨hb, hk, hkt, ?_⟩
  rw [hk]
  obtain ⟨ei, et, _, _, _, he, hbi, hct, _⟩ := n9RegularIdealDualChart b c v hb hc
  exact ⟨v, ei, et, hv, hc, he, hbi, hct⟩

end Q484.Local
