import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open CategoryTheory Q484.Geometry Q484.Rank Q484.Curve WeierstrassCurve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ

theorem n37AffineRepresentatives40 [DecidableEq Ω]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (x : (descentCurve Ω).Point) :
    let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
    let P := e x
    let Q := e (ellipticCM algebraicI algebraicI_sq x)
    let U := c.rep Ω ((extendedPoints E).symm P)
    let V := c.rep Ω ((extendedPoints E).symm Q)
    tripleToAffine (descentProjective Ω) U = x ∧
    tripleToAffine (descentProjective Ω) V = ellipticCM algebraicI algebraicI_sq x := by
  intro e P Q U V
  change e.symm (e x) = x ∧
    e.symm (e (ellipticCM algebraicI algebraicI_sq x)) = ellipticCM algebraicI algebraicI_sq x
  exact ⟨e.symm_apply_apply _, e.symm_apply_apply _⟩

#print axioms n37AffineRepresentatives40
end Q484.Unnumbered
