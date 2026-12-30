import Rank37CMInfinity30
import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open CategoryTheory Q484.Geometry Q484.Rank Q484.Curve WeierstrassCurve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ

theorem n37CMRepresentatives37 [DecidableEq Ω]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (g : ambientBase E.variety Ω ⟶ ambientBase E.variety Ω) [IsMonHom g]
    (changeCoords : ∀ y : schemePoints (ambientBase E.variety Ω) (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm y)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (y.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    (r : Ω) (hr : r ^ 2 = 5) :
    let x := counterTwist r hr counterP
    let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
    let P := e x
    let Q := e (ellipticCM algebraicI algebraicI_sq x)
    let U := c.rep Ω ((extendedPoints E).symm P)
    let V := c.rep Ω ((extendedPoints E).symm Q)
    let W := c.rep Ω ((extendedPoints E).symm (-P))
    Additive.ofMul (P.toMul ≫ g) = Q ∧ Additive.ofMul (Q.toMul ≫ g) = -P ∧
    V.val ≈ ![-U.val 0, algebraicI * U.val 1, U.val 2] ∧
    W.val ≈ ![-V.val 0, algebraicI * V.val 1, V.val 2] := by
  intro x e P Q U V W
  have hP : Additive.ofMul (P.toMul ≫ g) = Q := by
    apply e.symm.injective
    have h : ellipticCM algebraicI algebraicI_sq (e.symm P) =
        e.symm (Additive.ofMul (P.toMul ≫ g)) :=
      cubicCM_triple _ _ (changeCoords P)
    rw [← h]
    dsimp only [P, Q]
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  have hUV := changeCoords P
  dsimp only at hUV
  rw [hP] at hUV
  have hQ : Additive.ofMul (Q.toMul ≫ g) = -P := by
    apply e.symm.injective
    rw [map_neg]
    exact (n37CMInfinity30 U V (c.rep Ω ((extendedPoints E).symm
      (Additive.ofMul (Q.toMul ≫ g)))) hUV (changeCoords Q)).2
  have hVW := changeCoords Q
  dsimp only at hVW
  rw [hQ] at hVW
  exact ⟨hP, hQ, hUV, hVW⟩

end Q484.Unnumbered
