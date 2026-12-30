import N9OpenKernelGluing
import N9ActualOpenDualRestriction


open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Local

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem n9ActualKernelDualFamily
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
      (∀ i W hi (D : R.Opens) (hd : D ≤ W) (u : ↥(K W)) (w : ↥(K D)),
        w.val = (R.presheaf.map (homOfLE hd).op).hom u.val →
        E i D (hd.trans hi) w = (R.presheaf.map (homOfLE hd).op).hom (E i W hi u)) := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro F G V a cut hav ha K b
  have reg := (n9ActualChartKernelGenerator j μ e fs k p hrange J hav ha).2.1
  have cancel (i : I) (W : R.Opens) (hi : W ≤ (V i).1) :=
    (n9ActualOpenDualRestriction j μ e fs k p hrange J hav ha i i W hi hi).1
  have frame (i : I) (W : R.Opens) (hi : W ≤ (V i).1) :
      ∃ e' : ↥(K W) →ₗ[↥(Γ(R,W))] ↥(Γ(R,W)), (K W).subtype = b i W hi • e' := by
    have hk : K W = Ideal.span ({b i W hi} : Set Γ(R,W)) :=
      (n9OpenKernelGluing J (V i) (a i) (ha i) (fun x hx => (reg i x hx).2) W hi).1
    rw [hk]
    obtain ⟨ei, _, _, _, _, _, he, _⟩ :=
      n9RegularIdealDualChart (b i W hi) (b i W hi) 1 (cancel i W hi) (by simp)
    exact ⟨ei, he⟩
  choose E hE using frame
  have coeff (i : I) (W : R.Opens) (hi : W ≤ (V i).1) (u : ↥(K W)) :
      E i W hi u * b i W hi = u.val := by
    rw [mul_comm]
    exact (LinearMap.congr_fun (hE i W hi) u).symm
  refine ⟨E,hE,coeff,?_,?_⟩
  · intro i t W hi ht
    obtain ⟨v,hv,_,hc,_⟩ := n9ChartOverlapPrincipalIdeal G i t fs k W hi ht
    change b t W ht = (v : ↥(Γ(R,W))) * b i W hi at hc
    refine ⟨v,hv,hc,?_⟩
    apply LinearMap.ext
    intro u
    apply cancel t W ht
    change E t W ht u * b t W ht =
      (↑(v⁻¹) : ↥(Γ(R,W))) * E i W hi u * b t W ht
    rw [coeff, hc, mul_mul_mul_comm, Units.inv_mul, one_mul, coeff]
  · intro i W hi D hd u w hw
    apply cancel i D (hd.trans hi)
    have hb : b i D (hd.trans hi) = (R.presheaf.map (homOfLE hd).op).hom (b i W hi) := by
      unfold b
      change _ = (R.presheaf.map (homOfLE hd).op)
        ((R.presheaf.map (homOfLE hi).op) (a i))
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    change E i D (hd.trans hi) w * b i D (hd.trans hi) =
      (R.presheaf.map (homOfLE hd).op).hom (E i W hi u) * b i D (hd.trans hi)
    rw [coeff, hw, hb, ← map_mul, coeff]

end Q484.Local
