import Rank37TwistPoint30
import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option maxHeartbeats 3600000 in
theorem n37TwistPair32 [DecidableEq (AlgebraicClosure ℚ)] (model : CounterModel)
    (nl : CounterNagellLutz) (r : AlgebraicClosure ℚ) (hr : r ^ 2 = 5) :
    let x := counterTwist r hr counterP
    let y := counterTwist (-r) (by rw [neg_sq, hr]) counterP
    let J := ellipticCM algebraicI algebraicI_sq
    let e := (model.c.t (AlgebraicClosure ℚ)).symm.trans (extendedPoints model.E)
    let P := e x
    let Q := e (J x)
    ∃ (h : (descentCurve (AlgebraicClosure ℚ)).Nonsingular (5/4) (3*r/8))
      (k : (descentCurve (AlgebraicClosure ℚ)).Nonsingular (-(5/4)) (algebraicI*(3*r/8))),
      P = e (.some (5/4) (3*r/8) h) ∧
      Q = e (.some (-(5/4)) (algebraicI*(3*r/8)) k) ∧
      e y = -P ∧ e (J y) = -Q ∧
      (∀ a b : ℤ, a • P + b • Q = 0 → a = 0 ∧ b = 0) ∧
      (∀ a b : ℤ, a • e y + b • e (J y) = 0 → a = 0 ∧ b = 0) := by
  intro x y J e P Q
  obtain ⟨h, hx⟩ := n37TwistPoint30 r hr
  have k : (descentCurve (AlgebraicClosure ℚ)).Nonsingular (-(5/4)) (algebraicI*(3*r/8)) := by
    apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    have he := h.1
    rw [descentCurveEquation] at he ⊢
    rw [mul_pow, algebraicI_sq, he]
    ring
  have hy : y = -x := n37TwistNegRoot30 r hr
  have hp : e y = -P := by rw [hy, map_neg]; rfl
  have hq : e (J y) = -Q := by rw [hy, map_neg, map_neg]; rfl
  have hind : ∀ a b : ℤ, a • P + b • Q = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    apply counter_point_independence x J (ellipticCM_square algebraicI algebraicI_sq x)
      (counterTwist_infinite r hr nl) a b
    apply e.injective
    rw [map_add, map_zsmul, map_zsmul, map_zero]
    exact hab
  refine ⟨h, k, congrArg e hx, ?_, hp, hq, hind, ?_⟩
  · change e (J (counterTwist r hr counterP)) = _
    rw [hx]
    rfl
  · intro a b hab
    apply hind a b
    rw [hp, hq, smul_neg, smul_neg, ← neg_add, neg_eq_zero] at hab
    exact hab

end Q484.Unnumbered
