import N9ActualKernelDualFamily

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Local

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem n9ActualKernelDualRestriction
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

    let K := fun W : R.Opens => RingHom.ker (J.subschemeι.app W).hom
    let b := fun (i : I) (W : R.Opens) (hi : W ≤ (V i).1) =>
      (R.presheaf.map (homOfLE hi).op).hom (a i)
    ∃ E : ∀ (i : I) (W : R.Opens), W ≤ (V i).1 → (↥(K W) →ₗ[↥(Γ(R,W))] ↥(Γ(R,W))),
      (∀ i W hi, (K W).subtype = b i W hi • E i W hi) ∧
      (∀ i W hi (u : ↥(K W)), E i W hi u * b i W hi = u.val) ∧
      (∀ i t W hi ht, ∃ v : (↥(Γ(R,W)))ˣ,
        (v : ↥(Γ(R,W))) = (R.presheaf.map (homOfLE ht).op).hom
          ((G.app (U L t)).hom (sectionEquiv L t (ratio L t i))) ∧
        b t W ht = (v : ↥(Γ(R,W))) * b i W hi ∧
        E t W ht = (↑(v⁻¹) : ↥(Γ(R,W))) • E i W hi) ∧
      (∀ i W hi (D : R.Opens) (hd : D ≤ W) (u : ↥(K W)),
        ∃! w : ↥(K D), w.val = (R.presheaf.map (homOfLE hd).op).hom u.val ∧
          E i D (hd.trans hi) w = (R.presheaf.map (homOfLE hd).op).hom (E i W hi u)) := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro F G V a cut hav ha K b
  obtain ⟨E,hE,hb,hv,hres⟩ := n9ActualKernelDualFamily j μ e fs k p hrange J hav ha
  refine ⟨E,hE,hb,hv,?_⟩
  intro i W hi D hd u
  have hu : (J.subschemeι.app W).hom u.val = 0 := u.property
  have hw : (R.presheaf.map (homOfLE hd).op).hom u.val ∈ K D := by
    change (J.subschemeι.app D).hom ((R.presheaf.map (homOfLE hd).op).hom u.val) = 0
    have e' := ConcreteCategory.congr_hom (J.subschemeι.naturality (homOfLE hd).op) u.val
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e'
    refine e'.trans ?_
    change (J.subscheme.presheaf.map _).hom ((J.subschemeι.app W).hom u.val) = 0
    rw [hu, map_zero]
  let w : ↥(K D) := ⟨_,hw⟩
  exact ⟨w, ⟨rfl,hres i W hi D hd u w rfl⟩, fun y hy => Subtype.ext hy.1⟩

end Q484.Local
