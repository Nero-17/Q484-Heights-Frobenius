import Mathlib

open CategoryTheory AlgebraicGeometry

theorem Q484.Local.n9SubschemeSectionKernel
    {R : Scheme.{0}} (I : R.IdealSheafData) (U : R.Opens) (hU : IsAffineOpen U)
    (a : Γ(R, U))
    (ha : I.ideal (⟨U, hU⟩ : R.affineOpens) = Ideal.span ({a} : Set Γ(R, U))) :
    Function.Surjective (I.subschemeι.app U) ∧
      RingHom.ker (I.subschemeι.app U).hom = Ideal.span ({a} : Set Γ(R, U)) := by
  exact ⟨I.subschemeι_app_surjective ⟨U, hU⟩,
    (I.ker_subschemeι_app ⟨U, hU⟩).trans ha⟩
