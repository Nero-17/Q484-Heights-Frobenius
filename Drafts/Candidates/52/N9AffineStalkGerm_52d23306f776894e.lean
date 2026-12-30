import Mathlib

theorem Q484.Local.n9AffineStalkGerm : ∀ {X : AlgebraicGeometry.Scheme.{0}} {U : X.Opens}
    (hU : AlgebraicGeometry.IsAffineOpen U) (η : U),
    ∃ e : Localization.AtPrime (hU.primeIdealOf η).asIdeal ≃+* X.presheaf.stalk η,
      ∀ g : X.presheaf.obj (Opposite.op U),
        e (algebraMap (X.presheaf.obj (Opposite.op U))
          (Localization.AtPrime (hU.primeIdealOf η).asIdeal) g) =
          (X.presheaf.germ U η.val η.property).hom g := by
  intro X U hU η
  letI : IsLocalization.AtPrime (X.presheaf.stalk η) (hU.primeIdealOf η).asIdeal :=
    hU.isLocalization_stalk η
  let e := IsLocalization.algEquiv (hU.primeIdealOf η).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf η).asIdeal) (X.presheaf.stalk η)
  refine ⟨e.toRingEquiv, ?_⟩
  intro g
  exact e.commutes g
