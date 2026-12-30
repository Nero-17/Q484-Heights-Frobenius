import Mathlib

set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry in
theorem Q484.Local.n9ZeroSchemeAffineQuotient :
    ∀ {R : Scheme.{0}} (I : R.IdealSheafData) (U : R.affineOpens)
      (a : Γ(R, U)) (ha : I.ideal U = Ideal.span ({a} : Set Γ(R, U))),
      RingHom.ker (I.subschemeι.app U).hom = Ideal.span ({a} : Set Γ(R, U)) ∧
      ∃ e : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) ≅
          CommRingCat.of (Γ(R, U) ⧸ Ideal.span ({a} : Set Γ(R, U))),
        I.subschemeι.app U =
          CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({a} : Set Γ(R, U)))) ≫ e.inv := by
  intro R I U a ha
  rw [← ha]
  exact ⟨I.ker_subschemeι_app U, I.subschemeObjIso U, I.subschemeι_app U⟩
