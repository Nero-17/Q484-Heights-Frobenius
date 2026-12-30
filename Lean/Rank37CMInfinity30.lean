import Q484.Curve.SectionTwelveCubic

namespace Q484.Unnumbered
open Q484.Curve Q484.Rank Q484.Geometry WeierstrassCurve WeierstrassCurve.Projective

theorem n37CMInfinity30 [DecidableEq (AlgebraicClosure ℚ)]
    (P Q R : ellipticTriple (descentProjective (AlgebraicClosure ℚ))) :
    Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2] →
    R.val ≈ ![-Q.val 0, algebraicI * Q.val 1, Q.val 2] →
    (P.val 2 = 0 → tripleToAffine _ Q = tripleToAffine _ P) ∧
    tripleToAffine _ R = -tripleToAffine _ P := by
  intro hQ hR
  constructor
  · intro hz
    rw [← cubicCM_triple P Q hQ]
    change ellipticCM algebraicI algebraicI_sq
      (Point.toAffine (descentProjective (AlgebraicClosure ℚ)) P.val) =
      Point.toAffine (descentProjective (AlgebraicClosure ℚ)) P.val
    rw [Point.toAffine_of_Z_eq_zero hz, map_zero]
  · rw [← cubicCM_triple Q R hR, ← cubicCM_triple P Q hQ]
    exact ellipticCM_square algebraicI algebraicI_sq _

end Q484.Unnumbered
