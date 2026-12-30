import N9ClosedChartPrimeComplMap
import N9ZeroSchemeStalkKernel
import N9ZeroSchemeStalkOrder

open CategoryTheory AlgebraicGeometry

namespace Q484.Local

theorem n9SubschemePrincipalStalkOrder
    {R : Scheme.{0}} (I : R.IdealSheafData) (z : I.subscheme)
    (U : R.Opens) (hU : IsAffineOpen U) (hz : I.subschemeι z ∈ U)
    (a : Γ(R, U))
    (ha : I.ideal ⟨U, hU⟩ = Ideal.span ({a} : Set Γ(R, U))) :
    RingHom.ker (I.subschemeι.stalkMap z).hom =
      Ideal.span ({R.presheaf.germ U (I.subschemeι z) hz a} :
        Set ↥(R.presheaf.stalk (I.subschemeι z))) ∧
    Ring.ord ↥(R.presheaf.stalk (I.subschemeι z))
      (R.presheaf.germ U (I.subschemeι z) hz a) =
      Module.length ↥(I.subscheme.presheaf.stalk z) ↥(I.subscheme.presheaf.stalk z) := by
  have hV := hU.preimage I.subschemeι
  have hker := (I.ker_subschemeι_app (⟨U, hU⟩ : R.affineOpens)).trans ha
  have hmap := n9ClosedChartPrimeComplMap I.subschemeι z U hU hV hz
  have hk := n9ZeroSchemeStalkKernel I.subschemeι z U hU hV hz a hker hmap
  exact ⟨hk, n9ZeroSchemeStalkOrder I.subschemeι z _ hk⟩

end Q484.Local
