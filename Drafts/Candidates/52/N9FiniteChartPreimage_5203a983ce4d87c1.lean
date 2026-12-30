import Mathlib

open CategoryTheory AlgebraicGeometry

theorem Q484.Local.n9FiniteChartPreimage :
∀ {I : Type} {R B P : AlgebraicGeometry.Scheme.{0}}
    (j : Quiver.Hom R B) [AlgebraicGeometry.IsClosedImmersion j]
    (μ : Quiver.Hom B B) [AlgebraicGeometry.IsFinite μ]
    (e : Quiver.Hom B P) [AlgebraicGeometry.IsClosedImmersion e]
    (U : I → P.Opens) (ha : ∀ i, AlgebraicGeometry.IsAffineOpen (U i))
    (hc : ∀ y : P, ∃ i, y ∈ U i),
    let G : Quiver.Hom R P :=
      CategoryTheory.CategoryStruct.comp j (CategoryTheory.CategoryStruct.comp μ e)
    AlgebraicGeometry.IsFinite G ∧
    ∀ η : R, ∃ (i : I) (V : R.Opens), AlgebraicGeometry.IsAffineOpen V ∧
      η ∈ V ∧ (∀ x : R, x ∈ V ↔ G x ∈ U i) := by
  intro I R B P j hj μ hμ e he U ha hc G
  haveI hG : AlgebraicGeometry.IsFinite G := by
    change AlgebraicGeometry.IsFinite (j ≫ μ ≫ e)
    infer_instance
  refine ⟨hG, ?_⟩
  intro η
  obtain ⟨i, hi⟩ := hc (G η)
  exact ⟨i, G ⁻¹ᵁ U i, (ha i).preimage G, hi, fun _ => Iff.rfl⟩
