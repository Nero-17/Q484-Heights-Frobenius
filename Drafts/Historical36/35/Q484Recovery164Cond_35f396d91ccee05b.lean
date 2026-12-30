import JPackFlexScaled
import JPackFlexJetDirections
namespace Q484.N28
open Q484.Katz Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CharZero K]

noncomputable def flexLift {R : Type} [CommRing R] (φ : K →+* R)
    (W V : WeierstrassCurve K) (x : R) : WeierstrassCurve R :=
  ⟨φ W.a₁ + φ V.a₁*x, φ W.a₂ + φ V.a₂*x, φ W.a₃ + φ V.a₃*x,
    φ W.a₄ + φ V.a₄*x, φ W.a₆ + φ V.a₆*x⟩

set_option maxHeartbeats 2600000 in
theorem flexJetInvariants (a r s t u : K)
    (ht : t^2 = r*(r-1)*(r-a)) (hst : 2*s*t = 3*r^2-2*(1+a)*r+a)
    (hs : s^2 = 3*r-(1+a)) (hu : u^3 = 2*t) (hu0 : u ≠ 0)
    (n : ℕ) :
    let x := PowerSeries.C ((2 : K)^n) * PowerSeries.X
    let W := flexLift PowerSeries.C (flexCenter s u) (flexDirection r u) x
    PowerSeries.C (u^4/12) * W.c₄ = Polynomial.aeval x (entry77LegA a) ∧
    PowerSeries.C (u^6/216) * W.c₆ = Polynomial.aeval x (entry77LegB a) := by
  intro x W
  let P := flexLift Polynomial.C (flexCenter s u) (flexDirection r u) Polynomial.X
  have point (y : K) :
      Polynomial.eval y (Polynomial.C (u^4/12) * P.c₄) = Polynomial.eval y (entry77LegA a) ∧
      Polynomial.eval y (Polynomial.C (u^6/216) * P.c₆) = Polynomial.eval y (entry77LegB a) := by
    obtain ⟨h4, h6⟩ := flex_scaled_invariants a r s t u (a+y) ht hst hs hu hu0
    rw [add_sub_cancel_left] at h4 h6
    constructor
    · rw [← h4, ← div_mul_eq_mul_div]
      simp [P, flexLift, entry77AffineCurve, c₄, b₂, b₄]
    · rw [← h6, ← div_mul_eq_mul_div]
      simp [P, flexLift, entry77AffineCurve, c₆, b₂, b₄, b₆]
  have liftEq (p q : Polynomial K)
      (h : ∀ y : K, Polynomial.eval y p = Polynomial.eval y q) :
      Polynomial.aeval x p = Polynomial.aeval x q :=
    congrArg (Polynomial.aeval x) (Polynomial.funext h)
  have mapC (z : K) : algebraMap K (PowerSeries K) z = PowerSeries.C z := rfl
  constructor
  · simpa [P, W, flexLift, c₄, b₂, b₄, Polynomial.aeval_C, mapC] using
      liftEq _ _ (fun y => (point y).1)
  · simpa [P, W, flexLift, c₆, b₂, b₄, b₆, Polynomial.aeval_C, mapC] using
      liftEq _ _ (fun y => (point y).2)

end Q484.N28
