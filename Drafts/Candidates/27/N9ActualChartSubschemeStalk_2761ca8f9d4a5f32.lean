import N9SubschemePrincipalStalkOrder
import N9ActualLayerPairedDegree

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Local

theorem n9ActualChartSubschemeStalk
    {R B : Scheme.{0}} {I L : Type} [Field L]
    (j : R ⟶ B) [IsClosedImmersion j] (F : B ⟶ space I L) [IsAffineHom F]
    (C : Finset B) (u : ↥C → I) (f : ↥(grading I L 1))
    (J : R.IdealSheafData) (x : ↥C → R)
    (hx : ∀ q, x q ∈ (j ≫ F) ⁻¹ᵁ U L (u q))
    (z : ↥C → J.subscheme) (hz : ∀ q, J.subschemeι (z q) = x q)
    (ha : ∀ q, J.ideal ⟨(j ≫ F) ⁻¹ᵁ U L (u q), (affine_U L (u q)).preimage (j ≫ F)⟩ =
      Ideal.span ({((j ≫ F).app (U L (u q))).hom
        (chartEquiv L (u q) (specialize L (u q) f.val))} :
          Set Γ(R, (j ≫ F) ⁻¹ᵁ U L (u q)))) :
    ∀ q : ↥C,
      let g := (R.presheaf.germ ((j ≫ F) ⁻¹ᵁ U L (u q)) (x q) (hx q)).hom
        (((j ≫ F).app (U L (u q))).hom (chartEquiv L (u q) (specialize L (u q) f.val)))
      RingHom.ker (J.subschemeι.stalkMap (z q)).hom =
        Ideal.span ({(hz q).symm ▸ g} : Set ↥(R.presheaf.stalk (J.subschemeι (z q)))) ∧
      Ring.ord ↥(R.presheaf.stalk (x q)) g =
        Module.length ↥(J.subscheme.presheaf.stalk (z q)) ↥(J.subscheme.presheaf.stalk (z q)) := by
  have hxeq : x = fun q => J.subschemeι (z q) := funext fun q => (hz q).symm
  subst x
  intro q
  exact n9SubschemePrincipalStalkOrder J (z q) ((j ≫ F) ⁻¹ᵁ U L (u q))
    ((affine_U L (u q)).preimage (j ≫ F)) (hx q)
    (((j ≫ F).app (U L (u q))).hom (chartEquiv L (u q) (specialize L (u q) f.val))) (ha q)

end Q484.Local
