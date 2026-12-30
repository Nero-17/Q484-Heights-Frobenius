import N9VeroneseStalkTransition

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Projection.Veronese
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9PulledChartCocycle
    {I L : Type} [Field L] {R : Scheme.{0}} (G : R ⟶ space I L)
    (i j k : I) (W : R.Opens) (hi : W ≤ G ⁻¹ᵁ U L i) (hj : W ≤ G ⁻¹ᵁ U L j) :
    let r := fun (m : I) (hm : W ≤ G ⁻¹ᵁ U L m) (n : I) =>
      (R.presheaf.map (homOfLE hm).op).hom
        ((G.app (U L m)).hom (sectionEquiv L m (ratio L m n)))
    r i hi j * r j hj k = r i hi k := by
  intro r
  apply TopCat.Presheaf.section_ext R.sheaf W
  intro x hx
  let u := R.fromSpecStalk x ≫ G
  let ρ := (Scheme.ΓSpecIso (R.presheaf.stalk x)).hom.hom
  obtain ⟨ti, ei⟩ := Q484.Local.n9StalkChartPull G x (U L i) (hi hx)
  obtain ⟨tj, ej⟩ := Q484.Local.n9StalkChartPull G x (U L j) (hj hx)
  have hi' (n : I) : (R.presheaf.germ W x hx).hom (r i hi n) = ρ (coord u i ti n) := by
    unfold r
    rw [R.presheaf.germ_res_apply (homOfLE hi) x hx]
    exact (ei (sectionEquiv L i (ratio L i n))).symm
  have hj' : (R.presheaf.germ W x hx).hom (r j hj k) = ρ (coord u j tj k) := by
    unfold r
    rw [R.presheaf.germ_res_apply (homOfLE hj) x hx]
    exact (ej (sectionEquiv L j (ratio L j k))).symm
  change (R.presheaf.germ W x hx).hom (r i hi j * r j hj k) =
    (R.presheaf.germ W x hx).hom (r i hi k)
  rw [map_mul, hi', hj', hi', ← map_mul, coord_transition]
