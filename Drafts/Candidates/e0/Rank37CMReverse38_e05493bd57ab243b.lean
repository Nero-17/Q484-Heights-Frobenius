import Q484.Curve.SectionTwelveCubic

namespace Q484.Unnumbered
open Q484.Geometry Q484.Curve Q484.Rank WeierstrassCurve WeierstrassCurve.Projective
local notation "Ω" => AlgebraicClosure ℚ

theorem n37CMReverse38 [DecidableEq Ω]
    (P Q : ellipticTriple (descentProjective Ω)) :
    ellipticCM algebraicI algebraicI_sq (tripleToAffine (descentProjective Ω) P) =
      tripleToAffine (descentProjective Ω) Q ↔
    Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2] := by
  refine ⟨?_, cubicCM_triple P Q⟩
  intro h
  let R : Fin 3 → Ω := ![-P.val 0, algebraicI * P.val 1, P.val 2]
  have hn : R ≠ 0 := by
    intro he
    apply P.property.1
    funext i
    fin_cases i
    · have hx : -P.val 0 = 0 := congrFun he 0
      exact neg_eq_zero.mp hx
    · have hy : algebraicI * P.val 1 = 0 := congrFun he 1
      exact (mul_eq_zero.mp hy).resolve_left algebraicI_ne_zero
    · exact congrFun he 2
  have he : (descentProjective Ω).Equation R := by
    by_cases hz : P.val 2 = 0
    · have hzR : R 2 = 0 := hz
      apply (equation_of_Z_eq_zero hzR).mpr
      change (-P.val 0) ^ 3 = 0
      rw [X_eq_zero_of_Z_eq_zero P.property.2 hz, neg_zero, zero_pow (by decide : 3 ≠ 0)]
    · have hzR : R 2 ≠ 0 := hz
      apply (equation_of_Z_ne_zero hzR).mpr
      have hp := (equation_of_Z_ne_zero hz).mp P.property.2
      change (descentCurve Ω).Equation (-P.val 0 / P.val 2)
        (algebraicI * P.val 1 / P.val 2)
      rw [descentCurveEquation, neg_div, mul_div_assoc, mul_pow, algebraicI_sq,
        (descentCurveEquation _ _).mp hp]
      ring
  let T : ellipticTriple (descentProjective Ω) := ⟨R, hn, he⟩
  have ht := cubicCM_triple P T (Setoid.refl _)
  exact (tripleToAffine_eq_iff (descentProjective Ω) Q T).mp (h.symm.trans ht)

end Q484.Unnumbered
