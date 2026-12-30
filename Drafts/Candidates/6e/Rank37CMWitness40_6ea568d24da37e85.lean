import Rank37CMReverse38
import Rank37CMRepresentatives37

namespace Q484.Unnumbered
open CategoryTheory Q484.Geometry Q484.Curve Q484.Rank WeierstrassCurve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ

theorem n37CMWitness40 [DecidableEq Ω]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (hi : ellipticCM algebraicI algebraicI_sq ∈ geometricEllipticEnd E (c.coordinates.t Ω)) :
    ∃ g : ambientBase E.variety Ω ⟶ ambientBase E.variety Ω, IsMonHom g ∧
      (∀ y : schemePoints (ambientBase E.variety Ω) (fieldSource Ω),
        let U := c.rep Ω ((extendedPoints E).symm y)
        let V := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (y.toMul ≫ g)))
        V.val ≈ ![-U.val 0, algebraicI * U.val 1, U.val 2]) ∧
      ∀ (r : Ω) (hr : r ^ 2 = 5),
        let x := counterTwist r hr counterP
        let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
        let P := e x
        let Q := e (ellipticCM algebraicI algebraicI_sq x)
        Additive.ofMul (P.toMul ≫ g) = Q ∧ Additive.ofMul (Q.toMul ≫ g) = -P := by
  obtain ⟨g, hg, act⟩ := hi
  letI : IsMonHom g := hg
  have coords (y : schemePoints (ambientBase E.variety Ω) (fieldSource Ω)) :
      let U := c.rep Ω ((extendedPoints E).symm y)
      let V := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (y.toMul ≫ g)))
      V.val ≈ ![-U.val 0, algebraicI * U.val 1, U.val 2] := by
    intro U V
    exact (n37CMReverse38 U V).mp (act y)
  refine ⟨g, hg, coords, ?_⟩
  intro r hr
  have h := n37CMRepresentatives37 E c g coords r hr
  exact ⟨h.1, h.2.1⟩

end Q484.Unnumbered
