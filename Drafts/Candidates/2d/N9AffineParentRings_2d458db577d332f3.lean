import Mathlib

theorem Q484.Local.n9AffineParentRings : ∀ {R P : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral R]
    [AlgebraicGeometry.IsLocallyNoetherian R] (G : Quiver.Hom R P)
    (U : P.Opens) (η : R) (hη : G η ∈ U),
    ∃ V : R.Opens, AlgebraicGeometry.IsAffineOpen V ∧ η ∈ V ∧
      (∀ x : R, x ∈ V → G x ∈ U) ∧
      IsDomain ↥(R.presheaf.obj (Opposite.op V)) ∧
      IsNoetherianRing ↥(R.presheaf.obj (Opposite.op V)) := by
  intro R P _ _ G U η hη
  obtain ⟨V, hV, hmem, hsub⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
    (X := R) (x := η) (U := (TopologicalSpace.Opens.map G.base).obj U) hη
  letI : Nonempty ↥V := ⟨⟨η, hmem⟩⟩
  refine ⟨V, hV, hmem, fun _ hx => hsub hx, ?_, ?_⟩
  · exact AlgebraicGeometry.IsIntegral.component_integral V
  · exact AlgebraicGeometry.IsLocallyNoetherian.component_noetherian (X := R) ⟨V, hV⟩
