import Rank37CMInfinity30

namespace Q484.Unnumbered
open CategoryTheory Q484.Geometry Q484.Rank Q484.Curve WeierstrassCurve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ

theorem n37CMGeometric32 [DecidableEq Ω]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (g : ambientBase E.variety Ω ⟶ ambientBase E.variety Ω) [IsMonHom g]
    (changeCoords : ∀ y : schemePoints (ambientBase E.variety Ω) (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm y)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (y.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    (y : schemePoints (ambientBase E.variety Ω) (fieldSource Ω)) :
    let z : schemePoints (ambientBase E.variety Ω) (fieldSource Ω) := Additive.ofMul (y.toMul ≫ g)
    let P := c.rep Ω ((extendedPoints E).symm y)
    let Q := c.rep Ω ((extendedPoints E).symm z)
    let R := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (z.toMul ≫ g)))
    (P.val 2 = 0 → tripleToAffine (descentProjective Ω) Q = tripleToAffine (descentProjective Ω) P) ∧
    tripleToAffine (descentProjective Ω) R = -tripleToAffine (descentProjective Ω) P := by
  intro z P Q R
  exact n37CMInfinity30 P Q R (changeCoords y) (changeCoords z)

end Q484.Unnumbered
