import Q484.Projection.VeroneseTransition

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ActualChartCoordinateFrame
    {I L : Type} [Field L] {R : Scheme.{0}} (G : R ⟶ space I L)
    (i : I) (W : R.Opens) (hi : W ≤ G ⁻¹ᵁ U L i) :
    let c := fun k : I => (R.presheaf.map (homOfLE hi).op).hom
      ((G.app (U L i)).hom (chartEquiv L i (specialize L i (X k))))
    (∀ k : I, c k = (R.presheaf.map (homOfLE hi).op).hom
      ((G.app (U L i)).hom (sectionEquiv L i (ratio L i k)))) ∧
    c i = 1 ∧ ∀ s : Γ(R, W), ∃! a : Γ(R, W), a * c i = s := by
  intro c
  have hc (k : I) : chartEquiv L i (specialize L i (X k)) =
      sectionEquiv L i (ratio L i k) := by
    by_cases h : k = i
    · subst k
      rw [specialize_self, ratio_diag, map_one, map_one]
    · rw [specialize, eval₂Hom_X', dite_eq_right h, chartEquiv_X]
  have he : c i = 1 := by
    unfold c
    rw [specialize_self, map_one, map_one, map_one]
  refine ⟨fun k => ?_, he, fun s => ⟨s, ?_, ?_⟩⟩
  · unfold c
    rw [hc]
  · rw [he, mul_one]
  · intro a ha
    simpa only [he, mul_one] using ha
