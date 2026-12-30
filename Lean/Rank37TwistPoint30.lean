import Q484.Rank.CounterTwist

namespace Q484.Unnumbered
open WeierstrassCurve.Affine Q484.Curve Q484.Rank

theorem n37TwistPoint30 {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (r : K) (hr : r ^ 2 = 5) :
    ∃ h : (descentCurve K).Nonsingular (5/4) (3*r/8),
      counterTwist r hr counterP = .some (5/4) (3*r/8) h := by
  have hn : r ≠ 0 := by
    intro he
    norm_num [he] at hr
  have h : (descentCurve K).Nonsingular (5/4) (3*r/8) := by
    apply equation_iff_nonsingular.mp
    rw [descentCurveEquation]
    simp only [div_pow, mul_pow, hr]
    ring
  obtain ⟨h0, he⟩ : ∃ h0 : (descentCurve K).Nonsingular
      (algebraMap ℚ K (25/4) / 5) (algebraMap ℚ K (75/8) / (5*r)),
      counterTwist r hr counterP = .some _ _ h0 := by
    refine ⟨?_, ?_⟩
    · apply equation_iff_nonsingular.mp
      rw [descentCurveEquation]
      simp only [map_div₀, map_ofNat, div_pow, mul_pow, hr]
      ring
    · rfl
  refine ⟨h, ?_⟩
  rw [he, Point.some.injEq]
  constructor
  · norm_num
  · simp only [map_div₀, map_ofNat]
    apply (div_eq_iff (mul_ne_zero (by norm_num : (5 : K) ≠ 0) hn)).2
    linear_combination (-15 / 8 : K) * hr

theorem n37TwistNegRoot30 {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (r : K) (hr : r ^ 2 = 5) :
    counterTwist (-r) (by rw [neg_sq, hr]) counterP = -(counterTwist r hr counterP) := by
  obtain ⟨h, he⟩ := n37TwistPoint30 r hr
  obtain ⟨h', he'⟩ := n37TwistPoint30 (-r) (by rw [neg_sq, hr])
  rw [he', he, Point.neg_some, Point.some.injEq]
  simp [negY, descentCurve]
  <;> ring

end Q484.Unnumbered
