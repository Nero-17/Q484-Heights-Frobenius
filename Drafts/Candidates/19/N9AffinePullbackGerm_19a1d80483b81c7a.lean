import N9AffineStalkGerm

open CategoryTheory AlgebraicGeometry

theorem Q484.Local.n9AffinePullbackGerm : ∀ {R P : AlgebraicGeometry.Scheme.{0}} (G : AlgebraicGeometry.Scheme.Hom R P) (U : P.Opens)
    {V : R.Opens} (hV : AlgebraicGeometry.IsAffineOpen V)
    (hi : ∀ x : R, x ∈ V → G x ∈ U) (η : V),
    ∃ E : Localization.AtPrime (hV.primeIdealOf η).asIdeal ≃+* R.presheaf.stalk η,
      ∀ s : P.presheaf.obj (Opposite.op U),
        E (algebraMap (R.presheaf.obj (Opposite.op V))
          (Localization.AtPrime (hV.primeIdealOf η).asIdeal)
          ((G.appLE U V (fun {x} hx => hi x hx)).hom s)) =
          (G.stalkMap η.val).hom
            ((P.presheaf.germ U (G η.val) (hi η.val η.property)).hom s) := by
  intro R P G U V hV hi η
  obtain ⟨E, hE⟩ := Q484.Local.n9AffineStalkGerm hV η
  refine ⟨E, ?_⟩
  intro s
  rw [hE]
  let i : V ⟶ G ⁻¹ᵁ U := homOfLE (fun {x} hx => hi x hx)
  exact (R.presheaf.germ_res_apply i η.val η.property (G.app U s)).trans
    (G.germ_stalkMap_apply U η.val (hi η.val η.property) s).symm
